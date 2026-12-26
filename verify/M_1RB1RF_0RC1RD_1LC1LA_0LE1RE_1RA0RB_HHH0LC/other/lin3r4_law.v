From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3s7_blk.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Lemma offp_ge1 x l : nfz x = true -> 1 <= offp x l.
Proof. destruct x; cbn; intro H; try discriminate; lia. Qed.
Lemma valW_app_ge u v : NF u -> N.of_nat (length u) + valW v <= valW (u ++ v).
Proof.
  induction u as [|x u IH]; intro HN; [cbn; lia|]. inversion HN as [|? ? Hx HN']; subst.
  cbn [app valW length]. pose proof (offp_ge1 x (LpN (length (u ++ v))) Hx). specialize (IH HN'). lia.
Qed.
Local Open Scope nat_scope.
