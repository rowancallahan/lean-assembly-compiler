-- tr [-cds] SET1 [SET2] < FILE: characters of SET1 become those of SET2; -d: they go; -s: equal ones in a row become one; -c: all characters not in SET1.
-- SET: characters, a-z, \n \t \\ \a \b \f \r \v \NNN (octal), [:alpha:] [:digit:] [:alnum:] [:upper:] [:lower:] [:space:] [:blank:] [:punct:] [:print:] [:graph:] [:cntrl:] [:xdigit:].
-- lib: Text Args Opts
-- stdin: yes
-- args: count
-- status: first
def m (x : List UInt8) : List UInt8 := []
