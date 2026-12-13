import K28CertifiedRowKernel

-- External discovery only: inspect the actual residual-source labels.
#eval (List.range 32).map KrylovData.residualRow
#eval ((List.range 9200).filter (fun i => KrylovData.residualRow i < 133640)).take 4
