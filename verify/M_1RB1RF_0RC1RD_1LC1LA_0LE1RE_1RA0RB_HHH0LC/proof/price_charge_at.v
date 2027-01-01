(* The charge 12P+16+4x of a price x at the size P, and the price that it leaves to the register at its contact. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require price_register size_costs.
From L3 Require Import register_size.
Import price_register size_costs.
Local Open Scope Z_scope.
Definition chargeAt P x := 12*Z.of_nat P+16+4*x.
(* What a call can cost at most. Up to this price the child is sent whole and the gap that comes back is large, paid or not. *)
Definition callable P x := 15*chargeAt P x<=352*p4 P.
(* A register that stands at the contact of the price x has itself the price 24X - A. *)
Lemma contact_charge P x : RegSz P -> 4*(AP P+2-x)+22-Z.of_N (6*register_jump.LpN P)=24*p4 P-chargeAt P x.
Proof. intro R. pose proof (AP_R P R). pose proof (L_A P). unfold chargeAt. lia. Qed.
