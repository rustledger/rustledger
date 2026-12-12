CLI-layout file with a literal newline inside a string (the `simplefin` CLI does
this). Strict JSON rejects it: the importer must either accept it (treat as a space) or
report file + line precisely. Never a panic or silent skip.
