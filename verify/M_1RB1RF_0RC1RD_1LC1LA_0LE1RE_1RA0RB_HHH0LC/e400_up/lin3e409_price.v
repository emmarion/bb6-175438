From L3 Require lin3w_wipe.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e233_mark lin3e233_train lin3e233_middle lin3e366_train lin3e116_abs lin3e213_train lin3e401_first lin3e401_scale lin3e126_foldz lin3e402_end lin3e402_gate lin3e402_band lin3e402_finish lin3e403_walk lin3e242_fall lin3e197_span lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma train_token q p I l B dst :
 far_scale q p -> enoughV q p I -> bres I=1 ->
 outcome true (p+S q) (trv p (pairV q p I)) l B dst ->
 exists X, dst=died (p+S q) l X /\
 (p4 (S (S (p+S q)))<=Z.of_nat X-2)%Z.
Proof.
 intros Scale E M (X & Eq & Pay). exists X. split;[exact Eq|].
 pose proof (train_band _ _ _ (proj1 Scale) E) as (Low & High).
 pose proof (clearance _ _ Scale) as (_ & A1).
 unfold weightV in High. rewrite M in High. cbn [Nat.eqb] in High.
 set (y:=p+S q) in *. set (t:=trv p (pairV q p I)) in *.
 pose proof (four_pos p).
 assert (C: (0<=mdvZ (Z.of_nat y))%Z) by (unfold mdvZ;nia).
 unfold oneEnd in Pay. lia.
Qed.
Lemma return_price q e p b I j l dst :
 scales3 q (e-2) -> lin3e233_middle.middle q I ->
 far_scale (sizeD q (e-2)) p -> (Z.of_nat b<=p4 (z3 q (e-2)))%Z ->
 b mod 4=1 -> paid_out q e p I b j l dst ->
 let y:=p+S (sizeD q (e-2)) in
 exists X, dst=exit4 (S y) l X 0 0inf /\ 3<=X /\
 (p4 (S (S y))<=Z.of_nat X-2)%Z.
Proof.
 intros Scale Middle Far Top One H y.
 pose proof (enough_train q e I b p Scale Middle Far Top) as E.
 assert (M:bres (valueD (e-2) I-Z.of_nat b)=1).
 { unfold bres,valueD. pose proof (Nat.div_mod b 4 ltac:(lia)). lia. }
 unfold paid_out in H. cbv zeta in H. rewrite One in H.
 destruct (train_token _ _ _ _ _ _ Far E M H) as (X & Eq & Price).
 exists X. split.
 - fold y in Eq. rewrite Eq. unfold died,exit4,lin3w_wipe.CHr,lin3e197_span.behind.
   replace (S y-1) with y by lia. replace (6*Lp y+2) with (S (S (6*Lp y))) by lia. reflexivity.
 - fold y in Price. split;[pose proof (four_pos (S (S y)));lia|exact Price].
Qed.
