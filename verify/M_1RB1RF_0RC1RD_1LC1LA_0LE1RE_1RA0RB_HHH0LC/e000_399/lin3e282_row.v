From L3 Require lin3e257_gate lin3e27_inv lin3e281_clear lin3e34_tr lin3e38_up lin3e40_lvg lin3e41_tow.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e257_gate lin3e34_tr lin3e281_clear lin3e40_lvg lin3e27_inv.
Local Open Scope nat_scope.
Definition reserve d a := (B0of (dP d) (dM d)<=Z.of_N (a-2))%Z.
Fixpoint top_reserve ds a : Prop :=
 match ds with
 | []=>False
 | d::t=>match t with []=>reserve d a | _::_=>top_reserve t a end
 end.
Definition begins st r := match rsOf st with []=>True | x::_=>x=r end.
Local Opaque B0of lin3e9_unit.KR lin3e20_zone.Pnx outR.
Lemma row_link d r s a :
 LvD d -> InvLd d s -> Firstd d r (rsOf s) -> roomR d r (length (rsOf s)) ->
 reserve d a -> InvLd d (empty_row d r s a) /\ begins (empty_row d r s a) r.
Proof.
 intros D H F C Y.
 pose proof (crossG_core _ _ _ _ _ _ _ _ _ _ _ D (rsOf s) r 4096%N (proj1 H) F
   C (N.le_refl _)) as P.
 cbv zeta in P. destruct P as (_ & V & _ & _ & _ & _ & _ & _ & _ & tl & E).
 split.
 - split;[|exact Y]. unfold empty_row. cbn [fst].
   rewrite removelast_firstn_len. apply TrGL_firstn. exact V.
 - unfold begins,empty_row. cbn [rsOf fst]. rewrite E. apply hd_removelast.
Qed.
