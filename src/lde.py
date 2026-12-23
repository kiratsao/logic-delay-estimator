import sys
import cli
import ux_cli


def main():
    if len(sys.argv) > 1 and sys.argv[1] in ux_cli.SUBCOMMANDS:
        sys.exit(ux_cli.dispatch(sys.argv[1:]))
    cli.main()


if __name__ == "__main__":
    main()
