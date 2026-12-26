From BusyCoq Require BB62 Helper.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Lemma zeros_blank k : [S0]^^k *> 0inf = 0inf.
Proof.
  induction k as [|k IH]; [reflexivity|]. cbn [lpow app Str_app]. rewrite IH. symmetry. apply const_unfold.
Qed.
