From L3 Require lin3e224_class lin3e321_band lin3e438_band lin3e438_quad.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e224_class lin3e321_band lin3e438_quad lin3e438_band.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition sixC := constants 1273.
Definition sixR := rescale (1000*2^1203).
Lemma six_band :
 995*sixC*unit_size 6<=sixR*send_weight 6 6708 1675<=1005*sixC*unit_size 6.
Proof.
 exact (scaled_send 6 6708 1675 1273 (1000*2^1203) ltac:(lia)
  ltac:(unfold largeExp;vm_compute;discriminate) meter792).
Qed.
Local Opaque lin3e27_geo.lam2 lin3e302_pure.factor lin3e434_base.input_weight lin3e27_geo.muL lin3e223_place.upperP.
Local Transparent lin3e27_geo.lam2 lin3e27_geo.muL.
