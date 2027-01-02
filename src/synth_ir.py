"""Layer (0, 0): Typed synthetic IR nodes with __slots__, provenance, and canonical keys.

Pure Python standard library only; zero internal imports and zero mutable module globals.
"""

import copy as _pycopy
from enum import Enum
import hashlib
from reprlib import recursive_repr
from types import MappingProxyType

_UNSET = object()


class Provenance(str, Enum):
    """Explicit construction origin for every typed synthetic IR node."""

    UNKNOWN = "unknown"
    COND_BRANCH = "cond_branch"
    PROMOTE_MUX = "promote_mux"
    CASE_STMT = "case_stmt"
    LOOP_POPCOUNT = "loop_popcount"
    ACC_REMODEL = "acc_remodel"
    PORT_INPUT = "port_input"
    PORT_OUTPUT = "port_output"
    PORT_INOUT = "port_inout"
    FN_STRUCT_RETURN = "fn_struct_return"
    SUBST_STRUCT = "subst_struct"
    DYN_PART_WRITE = "dyn_part_write"
    DYN_ELEM_WRITE = "dyn_elem_write"
    EXPR_SELECT = "expr_select"
    EXPR_MEMBER = "expr_member"
    WIDTH_TAIL_SELECT = "width_tail_select"
    COVER_SUBKEYS = "cover_subkeys"
    COVER_LOOP_MERGE = "cover_loop_merge"
    COVER_FALLBACK = "cover_fallback"
    SSA_CHECKPOINT = "ssa_checkpoint"
    SSA_ARG_BIND = "ssa_arg_bind"
    SSA_GRAPH = "ssa_graph"
    SYNTH_TAG = "synth_tag"
    COMPAT_DICT = "compat_dict"


_META_ITEMS = (
    ("__capped", "capped"),
    ("__decl_width", "decl_width"),
    ("__decl_type", "decl_type"),
    ("__decl_is_union", "decl_is_union"),
    ("__decl_dims", "decl_dims"),
    ("__decl_elem_type", "decl_elem_type"),
    ("__decl_signed", "decl_signed"),
    ("__uninit_decl", "uninit_decl"),
    ("__w31lp", "w31lp"),
    ("__w31um", "w31um"),
    ("__snap_frozen", "snap_frozen"),
    ("__orig_src", "orig_src"),
    ("__folded_sym", "folded_sym"),
    ("__compound_op", "compound_op_meta"),
    ("__concat_lhs", "concat_lhs"),
    ("__multi_write", "multi_write"),
)

_META_SLOTS = tuple(slot for _k, slot in _META_ITEMS)
_META_RAW_SLOTS = tuple("_s_" + slot for slot in _META_SLOTS)


def _raw_slots(primary_items):
    return tuple("_s_" + slot for _k, slot in primary_items) + _META_RAW_SLOTS


class _SlotProp:
    """Descriptor exposing _s_<slot> while keeping SynthNode._present in sync."""

    __slots__ = ("_get", "_set", "_bit")

    def __init__(self, getter, setter, bit):
        self._get = getter
        self._set = setter
        self._bit = bit

    def __get__(self, obj, objtype=None):
        if obj is None:
            return self
        if obj._present & self._bit:
            return self._get(obj)
        return _UNSET

    def __set__(self, obj, val):
        if val is _UNSET:
            obj._present &= ~self._bit
            self._set(obj, None)
        else:
            self._set(obj, val)
            obj._present |= self._bit

    def __delete__(self, obj):
        obj._present &= ~self._bit
        self._set(obj, None)


def _clone_child_for_rename(val, transform_node):
    if isinstance(val, (dict, SynthNode)):
        return transform_node(val)
    if isinstance(val, list):
        return [
            transform_node(item) if isinstance(item, (dict, SynthNode)) else item
            for item in val
        ]
    return val


class SynthNode:
    """Base class for slotted synthetic IR nodes (never subclasses dict)."""

    __slots__ = ("provenance", "_present")
    __hash__ = None

    kind = ""
    _FIELD_MAP = MappingProxyType({})
    _SLOT_TO_KEY = MappingProxyType({})
    _ALL_SLOTS = ()
    _CHILD_SLOTS = ()
    _LIST_SLOTS = ()
    _DICT_SLOTS = ()
    _STRING_REF_SLOTS = ()
    _KEY_GET = MappingProxyType({})
    _KEY_SET = MappingProxyType({})
    _KW_SET = MappingProxyType({})
    _BIT_ITEMS = MappingProxyType({})
    _BIT_KEYS = MappingProxyType({})
    _BIT_RAW = MappingProxyType({})
    _BIT_COPY = MappingProxyType({})
    _CHILD_MASK = 0
    _BIT_CHILD = MappingProxyType({})
    _STR_REF_MASK = 0
    _BIT_STR_REF = MappingProxyType({})

    def __init_subclass__(cls, **kwargs):
        super().__init_subclass__(**kwargs)
        primary = cls.__dict__.get("_PRIMARY")
        if primary is None:
            return
        items = list(primary)
        seen = {k for k, _s in items}
        for k, s in _META_ITEMS:
            if k not in seen:
                items.append((k, s))
        cls._FIELD_MAP = MappingProxyType(dict(items))
        cls._SLOT_TO_KEY = MappingProxyType({s: k for k, s in items})
        cls._ALL_SLOTS = tuple(s for _k, s in items)

        list_set = set(cls._LIST_SLOTS)
        dict_set = set(cls._DICT_SLOTS)
        child_set = set(cls._CHILD_SLOTS)
        str_ref_set = set(cls._STRING_REF_SLOTS)

        key_get = {}
        key_set = {}
        kw_set = {}
        bit_items = {}
        bit_keys = {}
        bit_raw = {}
        bit_copy = {}
        bit_child = {}
        bit_str_ref = {}
        child_mask = 0
        str_ref_mask = 0

        for idx, (k, s) in enumerate(items):
            bit = 1 << idx
            raw = "_s_" + s
            desc = getattr(cls, raw)
            setattr(cls, s, _SlotProp(desc.__get__, desc.__set__, bit))
            key_get[k] = (bit, raw)
            key_set[k] = (bit, raw)
            kw_set[k] = (bit, raw)
            kw_set[s] = (bit, raw)
            bit_items[bit] = (k, raw)
            bit_keys[bit] = k
            bit_raw[bit] = raw
            copy_kind = 1 if s in list_set else (2 if s in dict_set else 0)
            bit_copy[bit] = (raw, copy_kind)
            if s in child_set:
                child_mask |= bit
                bit_child[bit] = (raw, s in dict_set)
            if s in str_ref_set:
                str_ref_mask |= bit
                bit_str_ref[bit] = raw

        cls._KEY_GET = key_get
        cls._KEY_SET = key_set
        cls._KW_SET = kw_set
        cls._BIT_ITEMS = bit_items
        cls._BIT_KEYS = bit_keys
        cls._BIT_RAW = bit_raw
        cls._BIT_COPY = bit_copy
        cls._CHILD_MASK = child_mask
        cls._BIT_CHILD = bit_child
        cls._STR_REF_MASK = str_ref_mask
        cls._BIT_STR_REF = bit_str_ref
        if "__snap_frozen" in key_get:
            cls._SNAP_FROZEN_BIT = key_get["__snap_frozen"][0]

    def __init__(self, provenance=Provenance.UNKNOWN, **kwargs):
        if type(provenance) is not Provenance and not isinstance(provenance, Provenance):
            raise TypeError(f"provenance must be Provenance, got {type(provenance).__name__}")
        self.provenance = provenance
        mask = 0
        if kwargs:
            kw_set = self._KW_SET
            for k, v in kwargs.items():
                entry = kw_set.get(k)
                if entry is None:
                    raise KeyError(f"{type(self).__name__} has no declared field {k!r}")
                if v is _UNSET:
                    mask &= ~entry[0]
                    setattr(self, entry[1], None)
                else:
                    setattr(self, entry[1], v)
                    mask |= entry[0]
        self._present = mask

    def __bool__(self):
        return True

    def __getitem__(self, key):
        if key == "kind":
            return self.kind
        entry = self._KEY_GET.get(key)
        if entry is None:
            raise KeyError(f"{type(self).__name__} has no declared field {key!r}")
        if self._present & entry[0]:
            return getattr(self, entry[1])
        raise KeyError(key)

    def get(self, key, default=None):
        if key == "kind":
            return self.kind
        entry = self._KEY_GET.get(key)
        if entry is not None and (self._present & entry[0]):
            return getattr(self, entry[1])
        return default

    def __setitem__(self, key, value):
        if key == "kind":
            if value != self.kind:
                raise KeyError(f"Cannot mutate {type(self).__name__}.kind to {value!r}")
            return
        entry = self._KEY_SET.get(key)
        if entry is None:
            raise KeyError(f"{type(self).__name__} has no declared field {key!r}")
        if value is _UNSET:
            self._present &= ~entry[0]
            setattr(self, entry[1], None)
        else:
            setattr(self, entry[1], value)
            self._present |= entry[0]

    def __delitem__(self, key):
        if key == "kind":
            raise KeyError("Cannot delete kind")
        entry = self._KEY_SET.get(key)
        if entry is None:
            raise KeyError(f"{type(self).__name__} has no declared field {key!r}")
        if not (self._present & entry[0]):
            raise KeyError(key)
        self._present &= ~entry[0]
        setattr(self, entry[1], None)

    def pop(self, key, *args):
        if len(args) > 1:
            raise TypeError(f"pop expected at most 2 arguments, got {1 + len(args)}")
        if key == "kind":
            raise KeyError("Cannot pop kind")
        entry = self._KEY_SET.get(key)
        if entry is None or not (self._present & entry[0]):
            if args:
                return args[0]
            raise KeyError(key)
        val = getattr(self, entry[1])
        self._present &= ~entry[0]
        setattr(self, entry[1], None)
        return val

    def setdefault(self, key, default=None):
        if key == "kind":
            return self.kind
        entry = self._KEY_SET.get(key)
        if entry is None:
            raise KeyError(f"{type(self).__name__} has no declared field {key!r}")
        if self._present & entry[0]:
            return getattr(self, entry[1])
        if default is not _UNSET:
            setattr(self, entry[1], default)
            self._present |= entry[0]
        return default

    def __contains__(self, key):
        if key == "kind":
            return True
        entry = self._KEY_GET.get(key)
        return entry is not None and bool(self._present & entry[0])

    def __iter__(self):
        yield "kind"
        bits = self._present
        if bits:
            bk = self._BIT_KEYS
            while bits:
                lb = bits & -bits
                yield bk[lb]
                bits ^= lb

    def keys(self):
        out = ["kind"]
        bits = self._present
        if bits:
            bk = self._BIT_KEYS
            while bits:
                lb = bits & -bits
                out.append(bk[lb])
                bits ^= lb
        return out

    def items(self):
        out = [("kind", self.kind)]
        bits = self._present
        if bits:
            bi = self._BIT_ITEMS
            while bits:
                lb = bits & -bits
                k, raw = bi[lb]
                out.append((k, getattr(self, raw)))
                bits ^= lb
        return out

    def values(self):
        out = [self.kind]
        bits = self._present
        if bits:
            br = self._BIT_RAW
            while bits:
                lb = bits & -bits
                out.append(getattr(self, br[lb]))
                bits ^= lb
        return out

    def __len__(self):
        return self._present.bit_count() + 1

    def update(self, mapping):
        items = mapping.items() if hasattr(mapping, "items") else mapping
        key_set = self._KEY_SET
        for k, v in items:
            if k == "kind":
                if v != self.kind:
                    raise KeyError(f"Cannot mutate {type(self).__name__}.kind to {v!r}")
                continue
            entry = key_set.get(k)
            if entry is None:
                raise KeyError(f"{type(self).__name__} has no declared field {k!r}")
            if v is _UNSET:
                self._present &= ~entry[0]
                setattr(self, entry[1], None)
            else:
                setattr(self, entry[1], v)
                self._present |= entry[0]

    def copy(self, *, deep_lists=False, **overrides):
        cls = type(self)
        dup = cls.__new__(cls)
        dup.provenance = self.provenance
        bits = self._present
        dup._present = bits
        if bits:
            bc = self._BIT_COPY
            if not deep_lists:
                while bits:
                    lb = bits & -bits
                    raw, _kc = bc[lb]
                    setattr(dup, raw, getattr(self, raw))
                    bits ^= lb
            else:
                while bits:
                    lb = bits & -bits
                    raw, kc = bc[lb]
                    val = getattr(self, raw)
                    if kc == 1 and isinstance(val, list):
                        val = list(val)
                    elif kc == 2 and isinstance(val, dict):
                        val = dict(val)
                    setattr(dup, raw, val)
                    bits ^= lb
        if overrides:
            kw_set = self._KW_SET
            mask = dup._present
            for k, v in overrides.items():
                if k == "provenance":
                    if type(v) is not Provenance and not isinstance(v, Provenance):
                        raise TypeError(f"provenance must be Provenance, got {type(v).__name__}")
                    dup.provenance = v
                else:
                    entry = kw_set.get(k)
                    if entry is None:
                        raise KeyError(f"{cls.__name__} has no declared field {k!r}")
                    if v is _UNSET:
                        mask &= ~entry[0]
                        setattr(dup, entry[1], None)
                    else:
                        setattr(dup, entry[1], v)
                        mask |= entry[0]
            dup._present = mask
        return dup

    def __copy__(self):
        return self.copy()

    def __deepcopy__(self, memo):
        cls = type(self)
        dup = cls.__new__(cls)
        memo[id(self)] = dup
        dup.provenance = self.provenance
        dup._present = 0
        bits = self._present
        if bits:
            br = self._BIT_RAW
            while bits:
                lb = bits & -bits
                raw = br[lb]
                setattr(dup, raw, _pycopy.deepcopy(getattr(self, raw), memo))
                dup._present |= lb
                bits ^= lb
        return dup

    def __getstate__(self):
        fields = {}
        bits = self._present
        if bits:
            bi = self._BIT_ITEMS
            while bits:
                lb = bits & -bits
                k, raw = bi[lb]
                fields[k] = getattr(self, raw)
                bits ^= lb
        return (self.provenance.value, fields)

    def __setstate__(self, state):
        prov_raw, fields = state
        self.provenance = Provenance(prov_raw)
        mask = 0
        key_set = self._KEY_SET
        for k, v in fields.items():
            entry = key_set.get(k)
            if entry is None:
                raise KeyError(f"{type(self).__name__} has no declared field {k!r}")
            if v is _UNSET:
                mask &= ~entry[0]
                setattr(self, entry[1], None)
            else:
                setattr(self, entry[1], v)
                mask |= entry[0]
        self._present = mask

    def rename(self, transform_node, transform_str=None):
        dup = self.copy(deep_lists=True)
        bits = dup._present & self._CHILD_MASK
        if bits:
            bch = self._BIT_CHILD
            while bits:
                lb = bits & -bits
                raw, is_dict = bch[lb]
                val = getattr(dup, raw)
                if val is not None:
                    if is_dict and isinstance(val, dict):
                        setattr(
                            dup,
                            raw,
                            {
                                dk: (transform_node(dv) if isinstance(dv, AST_NODE_TYPES) else dv)
                                for dk, dv in val.items()
                            },
                        )
                    elif isinstance(val, AST_NODE_TYPES):
                        setattr(dup, raw, transform_node(val))
                    elif isinstance(val, list):
                        setattr(dup, raw, _clone_child_for_rename(val, transform_node))
                bits ^= lb
        if transform_str is not None:
            sbits = dup._present & self._STR_REF_MASK
            if sbits:
                bsr = self._BIT_STR_REF
                while sbits:
                    lb = sbits & -sbits
                    raw = bsr[lb]
                    val = getattr(dup, raw)
                    if isinstance(val, str) and val:
                        setattr(dup, raw, transform_str(val))
                    sbits ^= lb
        return dup

    def to_dict(self, recursive=False):
        out = {"kind": self.kind}
        bits = self._present
        if bits:
            bi = self._BIT_ITEMS
            while bits:
                lb = bits & -bits
                k, raw = bi[lb]
                val = getattr(self, raw)
                if recursive:
                    val = _to_plain_recursive(val)
                out[k] = val
                bits ^= lb
        return out

    @classmethod
    def from_dict(cls, d, provenance=Provenance.COMPAT_DICT):
        if d.get("kind") != cls.kind:
            raise ValueError(f"Expected kind={cls.kind!r}, got {d.get('kind')!r}")
        if type(provenance) is not Provenance and not isinstance(provenance, Provenance):
            raise TypeError(f"provenance must be Provenance, got {type(provenance).__name__}")
        obj = cls.__new__(cls)
        obj.provenance = provenance
        mask = 0
        key_set = cls._KEY_SET
        for k, v in d.items():
            if k == "kind":
                continue
            entry = key_set.get(k)
            if entry is None:
                raise KeyError(f"{cls.__name__} has no declared field {k!r}")
            if v is _UNSET:
                mask &= ~entry[0]
                setattr(obj, entry[1], None)
            else:
                setattr(obj, entry[1], v)
                mask |= entry[0]
        obj._present = mask
        return obj

    @recursive_repr()
    def __repr__(self):
        parts = [f"provenance={self.provenance.value!r}"]
        bits = self._present
        if bits:
            bi = self._BIT_ITEMS
            while bits:
                lb = bits & -bits
                k, raw = bi[lb]
                parts.append(f"{k}={getattr(self, raw)!r}")
                bits ^= lb
        return f"{type(self).__name__}({', '.join(parts)})"


def _to_plain_recursive(val):
    if isinstance(val, SynthNode):
        return val.to_dict(recursive=True)
    if isinstance(val, list):
        return [_to_plain_recursive(x) for x in val]
    if isinstance(val, dict):
        return {k: _to_plain_recursive(v) for k, v in val.items()}
    return val


class ArtificialPopcount(SynthNode):
    """Typed synthetic node for accumulator/popcount reduction trees."""

    kind = "ArtificialPopcount"
    _PRIMARY = (
        ("lhs_ref", "lhs_ref"),
        ("operands", "operands"),
        ("acc_op", "acc_op"),
        ("no_csa", "no_csa"),
        ("serial_acc", "serial_acc"),
        ("guard_conds", "guard_conds"),
    )
    _CHILD_SLOTS = ("lhs_ref", "operands", "guard_conds")
    _LIST_SLOTS = ("operands", "guard_conds")
    __slots__ = _raw_slots(_PRIMARY)


class PortCrossing(SynthNode):
    """Typed synthetic node marking a module hierarchy port boundary."""

    kind = "PortCrossing"
    _PRIMARY = (
        ("port_name", "port_name"),
        ("expr", "expr"),
    )
    _CHILD_SLOTS = ("expr",)
    __slots__ = _raw_slots(_PRIMARY)


class InlinedStructReturn(SynthNode):
    """Typed synthetic node packaging per-field outputs of an inlined struct value."""

    kind = "InlinedStructReturn"
    _PRIMARY = (
        ("base", "base"),
        ("fields", "fields"),
        ("base_expr", "base_expr"),
    )
    _CHILD_SLOTS = ("fields", "base_expr")
    _DICT_SLOTS = ("fields",)
    __slots__ = _raw_slots(_PRIMARY)


class ArtificialExprSelect(SynthNode):
    """Typed synthetic node wrapping a bit/range/element select over an expression."""

    kind = "ArtificialExprSelect"
    _PRIMARY = (
        ("expr", "expr"),
        ("selectors", "selectors"),
        ("slot_tag", "slot_tag"),
        ("__mux_width", "mux_width"),
        ("__array_dims", "array_dims"),
    )
    _CHILD_SLOTS = ("expr", "selectors", "slot_tag")
    _LIST_SLOTS = ("selectors",)
    __slots__ = _raw_slots(_PRIMARY)


class ArtificialExprMember(SynthNode):
    """Typed synthetic node wrapping a struct/union member projection over an expression."""

    kind = "ArtificialExprMember"
    _PRIMARY = (
        ("expr", "expr"),
        ("member_tag", "member_tag"),
        ("selectors", "selectors"),
        ("__mux_width", "mux_width"),
        ("__array_dims", "array_dims"),
    )
    _CHILD_SLOTS = ("expr", "member_tag", "selectors")
    _LIST_SLOTS = ("selectors",)
    __slots__ = _raw_slots(_PRIMARY)


class ArtificialDynWriteSel(SynthNode):
    """Typed synthetic node representing a dynamically selected partial write."""

    kind = "ArtificialDynWriteSel"
    _PRIMARY = (
        ("expr", "expr"),
        ("selectors", "selectors"),
        ("target_base", "target_base"),
        ("__mux_width", "mux_width"),
        ("__dyn_elem_decode", "dyn_elem_decode"),
    )
    _CHILD_SLOTS = ("expr", "selectors")
    _LIST_SLOTS = ("selectors",)
    _STRING_REF_SLOTS = ("target_base",)
    __slots__ = _raw_slots(_PRIMARY)


class ArtificialCoverMax(SynthNode):
    """Typed synthetic node taking the conservative max across covering arms."""

    kind = "ArtificialCoverMax"
    _PRIMARY = (
        ("arms", "arms"),
        ("loop_conds", "loop_conds"),
        ("slot_tag", "slot_tag"),
        ("__mux_width", "mux_width"),
        ("__array_dims", "array_dims"),
    )
    _CHILD_SLOTS = ("arms", "loop_conds", "slot_tag")
    _LIST_SLOTS = ("arms", "loop_conds")
    __slots__ = _raw_slots(_PRIMARY)


class ArtificialMux(SynthNode):
    """Typed synthetic node for procedural/case/conditional mux merges."""

    kind = "ArtificialMux"
    _PRIMARY = (
        ("branches", "branches"),
        ("operands", "operands"),
        ("selects", "selects"),
        ("branch_origins", "branch_origins"),
        ("is_case", "is_case"),
        ("case_qualifier", "case_qualifier"),
        ("compound_op", "compound_op"),
        ("__opt_implicit_hold", "opt_implicit_hold"),
        ("__opt_hold_parent", "opt_hold_parent"),
        ("__opt_is_hold_parent", "opt_is_hold_parent"),
        ("__seq_non_else", "seq_non_else"),
        ("__loop_jump_conds", "loop_jump_conds"),
        ("__no_csa", "no_csa"),
        ("__serial_acc", "serial_acc"),
        ("__reassigned_select", "reassigned_select"),
        ("__key", "key"),
        ("__trace_key", "trace_key"),
        ("__trace_mod", "trace_mod"),
        ("__trace_psig", "trace_psig"),
        ("__mux_width", "mux_width"),
        ("__array_dims", "array_dims"),
    )
    _CHILD_SLOTS = ("branches", "operands", "selects", "loop_jump_conds")
    _LIST_SLOTS = (
        "branches",
        "operands",
        "selects",
        "branch_origins",
        "seq_non_else",
        "loop_jump_conds",
    )
    _STRING_REF_SLOTS = ("opt_hold_parent", "opt_is_hold_parent")
    __slots__ = _raw_slots(_PRIMARY)

    def unfreeze_copy(self):
        """Return a mutable copy with all list slots cloned and snap_frozen cleared."""
        dup = self.copy(deep_lists=True)
        if dup._present & self._SNAP_FROZEN_BIT:
            dup._present &= ~self._SNAP_FROZEN_BIT
            dup._s_snap_frozen = None
        return dup


class ArtificialTag(SynthNode):
    """Typed synthetic leaf tag node carrying a non-signal identifier string."""

    kind = "ArtificialTag"
    _PRIMARY = (("text", "text"),)
    __slots__ = _raw_slots(_PRIMARY)


class ArtificialSsaBind(SynthNode):
    """Typed synthetic node binding a checkpointed expression to an SSA slot tag."""

    kind = "ArtificialSsaBind"
    _PRIMARY = (
        ("slot_tag", "slot_tag"),
        ("expr", "expr"),
    )
    _CHILD_SLOTS = ("slot_tag", "expr")
    __slots__ = _raw_slots(_PRIMARY)


class ArtificialSsaSlot(SynthNode):
    """Typed synthetic node referencing a bound SSA slot tag."""

    kind = "ArtificialSsaSlot"
    _PRIMARY = (("slot_tag", "slot_tag"),)
    _CHILD_SLOTS = ("slot_tag",)
    __slots__ = _raw_slots(_PRIMARY)


class ArtificialSeqGraph(SynthNode):
    """Typed synthetic node wrapping SSA bindings and the resulting expression."""

    kind = "ArtificialSeqGraph"
    _PRIMARY = (
        ("bindings", "bindings"),
        ("result", "result"),
        ("__mux_width", "mux_width"),
        ("__array_dims", "array_dims"),
    )
    _CHILD_SLOTS = ("bindings", "result")
    _LIST_SLOTS = ("bindings",)
    __slots__ = _raw_slots(_PRIMARY)


SYNTH_CLASS_BY_KIND = MappingProxyType({
    cls.kind: cls
    for cls in (
        ArtificialPopcount,
        PortCrossing,
        InlinedStructReturn,
        ArtificialExprSelect,
        ArtificialExprMember,
        ArtificialDynWriteSel,
        ArtificialCoverMax,
        ArtificialMux,
        ArtificialTag,
        ArtificialSsaBind,
        ArtificialSsaSlot,
        ArtificialSeqGraph,
    )
})

AST_NODE_TYPES = (dict, SynthNode)
AST_CONTAINER_TYPES = (dict, SynthNode, list)
AST_SEQ_TYPES = (dict, SynthNode, list, tuple)


def is_ast_node(obj):
    return isinstance(obj, AST_NODE_TYPES)


def is_synth_node(obj):
    return isinstance(obj, SynthNode)


def node_kind(obj):
    if type(obj) is dict:
        return obj.get("kind", "")
    if isinstance(obj, SynthNode):
        return obj.kind
    if isinstance(obj, dict):
        return obj.get("kind", "")
    return ""


def shallow_copy(obj):
    if isinstance(obj, SynthNode):
        return obj.copy()
    return dict(obj)


def with_fields(obj, updates):
    if isinstance(obj, SynthNode):
        dup = obj.copy()
        dup.update(updates)
        return dup
    out = dict(obj)
    out.update(updates)
    return out


def from_dict(d, provenance=Provenance.COMPAT_DICT):
    kind = d.get("kind")
    cls = SYNTH_CLASS_BY_KIND.get(kind)
    if cls is None:
        raise ValueError(f"Unknown synthetic node kind: {kind!r}")
    return cls.from_dict(d, provenance=provenance)


def to_shard_tag(node, enc_fn):
    payload = {}
    for k, v in node.items():
        if k == "kind":
            continue
        payload[k] = enc_fn(v)
    return {"__synth__": [node.kind, node.provenance.value, payload]}


def from_shard_tag(tag_payload, dec_fn):
    kind, prov_raw, raw_fields = tag_payload
    cls = SYNTH_CLASS_BY_KIND.get(kind)
    if cls is None:
        raise ValueError(f"Unknown sharded synthetic node kind: {kind!r}")
    prov = Provenance(prov_raw)
    decoded = {"kind": kind}
    for k, v in raw_fields.items():
        decoded[k] = dec_fn(v)
    return cls.from_dict(decoded, provenance=prov)


class SynthVisitor:
    """Common typed visitor dispatching on concrete SynthNode subclass names."""

    def visit(self, node):
        if isinstance(node, SynthNode):
            method = getattr(self, f"visit_{type(node).__name__}", self.generic_visit)
            return method(node)
        return self.generic_visit(node)

    def generic_visit(self, node):
        if isinstance(node, SynthNode):
            out = []
            bits = node._present & node._CHILD_MASK
            if bits:
                bch = node._BIT_CHILD
                while bits:
                    lb = bits & -bits
                    raw, is_dict = bch[lb]
                    val = getattr(node, raw)
                    if val is not None:
                        if is_dict and isinstance(val, dict):
                            for dk in sorted(val.keys()):
                                out.append(self.visit(val[dk]))
                        elif isinstance(val, list):
                            for item in val:
                                out.append(self.visit(item))
                        elif isinstance(val, AST_NODE_TYPES):
                            out.append(self.visit(val))
                    bits ^= lb
            return out
        return None


_FAIL_CLOSED_FLAGS = ("__capped", "__uninit_decl", "__w31um", "__reassigned_select", "__multi_write")

_SUPPORTED_CANON_KINDS = frozenset((
    "IdentifierName",
    "IdentifierSelectName",
    "MemberAccessExpression",
    "ElementSelectExpression",
    "ElementSelect",
    "BitSelect",
    "RangeSelect",
    "SimpleRangeSelect",
    "AscendingRangeSelect",
    "DescendingRangeSelect",
    "ScopedName",
    "IntegerLiteralExpression",
    "IntegerVectorExpression",
    "UnbasedUnsizedLiteralExpression",
    "RealLiteralExpression",
    "StringLiteralExpression",
    "ParenthesizedExpression",
    "UnaryPrefixExpression",
    "UnaryLogicalNotExpression",
    "UnaryBitwiseNotExpression",
    "BinaryExpression",
    "BinaryAndExpression",
    "BinaryOrExpression",
    "BinaryXorExpression",
    "AddExpression",
    "SubtractExpression",
    "MultiplyExpression",
    "EqualityExpression",
    "ConditionalExpression",
    "ConcatenationExpression",
    "MultipleConcatenationExpression",
    "ArtificialTag",
    "ArtificialPopcount",
    "PortCrossing",
    "InlinedStructReturn",
    "ArtificialExprSelect",
    "ArtificialExprMember",
    "ArtificialDynWriteSel",
    "ArtificialCoverMax",
    "ArtificialMux",
))


def canonical_semantic_key(node, *, scope=None, bit_coords=None, type_coercion=None, tainted=False):
    """Return a deterministic hashable semantic key tuple, or None when failing closed."""
    if tainted:
        return None
    seen = set()

    def _build(cur, is_root=False):
        if cur is None or isinstance(cur, (bool, int, float, str)):
            return (type(cur).__name__, cur)
        if isinstance(cur, list):
            oid = id(cur)
            if oid in seen:
                return None
            seen.add(oid)
            try:
                out = []
                for item in cur:
                    ck = _build(item)
                    if ck is None:
                        return None
                    out.append(ck)
                return ("list", tuple(out))
            finally:
                seen.discard(oid)
        if not isinstance(cur, AST_NODE_TYPES):
            return None
        oid = id(cur)
        if oid in seen:
            return None
        seen.add(oid)
        try:
            k = node_kind(cur)
            if (not is_root and isinstance(cur, dict) and isinstance(cur.get("text"), str)
                    and set(cur.keys()) <= {"kind", "text", "trivia"}):
                return ("tok", k, cur["text"])
            if k not in _SUPPORTED_CANON_KINDS:
                return None
            for flag in _FAIL_CLOSED_FLAGS:
                if cur.get(flag):
                    return None
            items = []
            for key, val in sorted(cur.items(), key=lambda kv: kv[0]):
                if key in ("kind", "trivia", "__trace_key", "__trace_mod", "__trace_psig", "__key", "__snap_frozen", "__orig_src"):
                    continue
                if isinstance(val, dict) and k == "InlinedStructReturn" and key == "fields":
                    f_parts = []
                    for fk in sorted(val.keys()):
                        fv = _build(val[fk])
                        if fv is None:
                            return None
                        f_parts.append((fk, fv))
                    items.append((key, ("dict", tuple(f_parts))))
                elif isinstance(val, AST_NODE_TYPES):
                    cv = _build(val)
                    if cv is None:
                        return None
                    items.append((key, cv))
                elif isinstance(val, list):
                    cv = _build(val)
                    if cv is None:
                        return None
                    items.append((key, cv))
                elif val is None or isinstance(val, (bool, int, float, str)):
                    items.append((key, (type(val).__name__, val)))
                elif isinstance(val, tuple):
                    t_parts = []
                    for tv in val:
                        ck = _build(tv)
                        if ck is None:
                            return None
                        t_parts.append(ck)
                    items.append((key, ("tuple", tuple(t_parts))))
                else:
                    return None
            raw = (k, tuple(items))
            if len(repr(raw)) > 512:
                dig = hashlib.blake2b(repr(raw).encode("utf-8", errors="surrogateescape"), digest_size=16).hexdigest()
                return (k, "#H", dig)
            return raw
        finally:
            seen.discard(oid)

    body = _build(node, is_root=True)
    if body is None:
        return None
    return ("canon-v1", scope, bit_coords, type_coercion, body)


__all__ = [
    "Provenance",
    "SynthNode",
    "ArtificialPopcount",
    "PortCrossing",
    "InlinedStructReturn",
    "ArtificialExprSelect",
    "ArtificialExprMember",
    "ArtificialDynWriteSel",
    "ArtificialCoverMax",
    "ArtificialMux",
    "ArtificialTag",
    "ArtificialSsaBind",
    "ArtificialSsaSlot",
    "ArtificialSeqGraph",
    "SYNTH_CLASS_BY_KIND",
    "AST_NODE_TYPES",
    "AST_CONTAINER_TYPES",
    "AST_SEQ_TYPES",
    "is_ast_node",
    "is_synth_node",
    "node_kind",
    "shallow_copy",
    "with_fields",
    "from_dict",
    "to_shard_tag",
    "from_shard_tag",
    "SynthVisitor",
    "canonical_semantic_key",
]
