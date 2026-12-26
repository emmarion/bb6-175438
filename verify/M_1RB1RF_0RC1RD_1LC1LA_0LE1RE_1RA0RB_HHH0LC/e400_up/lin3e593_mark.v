From Coq Require Import Arith List Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e15_cross.
Import ListNotations.
From L3 Require Import lin3e40_x lin3e593_input lin3e592_base lin3e592_limit lin3e592_space lin3e592_marker lin3e592_landing lin3e591_adjust lin3e584_row lin3e593_lift lin3e270_range lin3e93_sweep.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma fourth_wok k u j :
 let P:=sizeAt k 2 in let h:=testWidth k 0 u in let X:=corrected k 0 u j in
 (lock 0 u<=k)%nat -> (j<=u/2)%nat -> WokG X ucf3A P h 3=true.
Proof.
 intros P h X H J. pose proof (base_room 0 u).
 destruct (width_margin k 0 u H) as ([B C] & V & _).
 change (rowIndex 0) with 2%nat in C,V. fold P h in B,C,V.
 destruct (marker_bound k 0 u j J H) as [L U]. fold X h in L,U.
 set (c:=AP P+3-X). set (y:=Z.to_N (X+16)).
 assert (D:Z.of_N y=X+16) by (unfold y;rewrite Z2N.id;lia).
 pose proof (fourth_last k u j y H J D) as T.
 pose proof (fourth_word k u j y 1 16 H J (or_introl (conj eq_refl eq_refl)) ltac:(fold X;lia)) as O.
 destruct (aligned_AP k 2 ltac:(lia)) as [v E]. fold P in E.
 assert (M:c mod 4=3).
 { apply (f_equal Z.of_N) in T. rewrite N2Z.inj_mod,D in T.
   change ((X+16) mod 256=200) in T. unfold c. rewrite !Z.mod_eq in * by lia. lia. }
 assert (W:Z.of_N (4^N.of_nat h)=p4 h) by (rewrite p4_eq;apply powN).
 assert (G:X+16<mZ h).
 { unfold mZ. rewrite Nat2Z.inj_succ,Z.pow_succ_r,<-p4_eq by lia. lia. }
 assert (A:Z.to_N ((AP P+16-(c-3)) mod mZ h)=y).
 { replace (AP P+16-(c-3)) with (X+16) by (unfold c;lia). rewrite Z.mod_small by lia. reflexivity. }
 pose proof (fourth_input P h c y ltac:(lia) ltac:(lia) M A ltac:(lia) T O) as F.
 unfold WokG in *. rewrite M in F. change (3 mod 4) with 3.
 replace (AP P+uD ucf3A-(c-3)) with (X+uD ucf3A-(3-3)) in F by (unfold c;lia). exact F.
Qed.
