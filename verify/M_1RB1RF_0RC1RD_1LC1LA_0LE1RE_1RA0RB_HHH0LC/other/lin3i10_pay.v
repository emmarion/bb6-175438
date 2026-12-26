From BusyCoq Require TM.
From L3 Require lin3e53_q3 lin3h102_exit lin3h102_rows lin3h84_ice.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e197_span lin3e233_train lin3e366_train lin3k_phi lin3w_wipe.
Import ListNotations.
From L3 Require Import lin3e38_lvk lin3e25_body lin3e621_exit lin3e620_ceil lin3e620_drop lin3e610_bound lin3e402_band lin3e401_first lin3e213_train lin3e409_rows lin3e116_abs lin3e605_rear lin3e401_scale lin3e402_end lin3e233_mark lin3e233_middle lin3e216_room lin3e214_end lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma one_low z p J :
 (10<=p)%nat -> (p+6<=z)%nat -> bres J=1%nat -> (4*J<=3*p4 (S z)+608)%Z ->
 (14*p4 (p+z)<=15*trv p (pairV z p J))%Z.
Proof.
 intros P L M C.
 pose proof (trv_formula p (pairV z p J)) as T.
 unfold pairV,firstV,priceV in *. cbv zeta in *. rewrite M in *. cbn [Nat.eqb] in *.
 pose proof (four_pos p) as P0. pose proof (four_pos z) as Z0.
 pose proof (compare_p4 (p+6) z L) as Cz. rewrite p4plus in Cz. change (p4 6) with 4096%Z in Cz.
 rewrite !fourS in *. rewrite p4plus.
 set (a:=p4 p) in *. set (c:=p4 z) in *.
 set (h:=((-J+3+4*c)/2)%Z) in *.
 assert (H:(c-151<=2*h)%Z) by (unfold h;lia).
 assert (K:(c<=4*(h-(2*(4*(4*a))-2))+4-(2*(4*a)-2)+2)%Z) by lia.
 pose proof (Z.mul_le_mono_nonneg_l _ _ a ltac:(lia) K) as Q.
 assert (X:(a*a*4096<=a*c)%Z) by (pose proof (Z.mul_le_mono_nonneg_l _ _ a ltac:(lia) Cz);lia).
 nia.
Qed.
Theorem ice_payments u q e b c l a G :
 let z:=sizeD q (e-2) in let r:=snd (lin3h102_rows.iceRear (u-1) z (b mod 4)) in
 64<=u-2 -> scales3 q (e-2) -> far_scale z (u-1) ->
 (Z.of_nat b<=p4 (z3 q (e-2)))%Z ->
 fundedDrop q e b (lin3h84_ice.iceFar (S u)) c l a G ->
 Fin r /\ exists v dst, 1<=v /\ exitBand u z v /\ c -[tm]->+ dst /\ exitForm l v r dst.
Proof.
 intros z r U Scale Size Top (j & Cap & Mid & Before).
 set (p:=u-1) in *.
 replace (S u) with (S (S p)) in Before by (unfold p;lia).
 destruct (lin3h102_exit.ice_exit q e p _ b j l c Scale Size Top Mid Before) as (dst & Path & Out).
 pose proof (enough_train _ _ _ _ _ Scale Mid Size Top) as E. cbv zeta in E. fold z in E.
 pose proof (paid_ceiling _ _ _ _ _ Scale Size Cap Top) as D. cbv zeta in D. fold z in D.
 pose proof (cross_top _ _ _ b Scale Mid) as Ct. fold z in Ct.
 pose proof (crossed_residue (e-2) (atOdd q a G) b) as Res.
 destruct (train_band _ _ _ (proj1 Size) E) as (Lo & Hi).
 unfold lin3h102_exit.ice_paid in Out. cbv zeta in Out. fold z in Out.
 set (J:=(valueD (e-2) (atOdd q a G)-Z.of_nat b)%Z) in *.
 set (t:=trv p (pairV z p J)) in *.
 set (y:=p+S z) in *.
 set (B:=j+trainMass (S (S (e-2)))+14+b+trainMass (S (S p))) in *.
 assert (Uy:u+z=y) by (unfold y,p;lia).
 assert (Y:10<=y /\ y<=4*p+1) by (unfold y;destruct Size as (A1 & A2 & A3);lia).
 pose proof (lin3e38_lvk.p4_lin y ltac:(lia)) as Lin. rewrite <-p4_eq in Lin.
 pose proof (lin3e38_lvk.p4_lin p ltac:(destruct Size;lia)) as LinP. rewrite <-p4_eq in LinP.
 pose proof (four_pos y) as Y0. pose proof (four_pos p) as P0.
 unfold r,lin3h102_rows.iceRear. cbv zeta. fold p y.
 unfold exitBand. rewrite Uy.
 destruct (Nat.eqb_spec (b mod 4) 1) as [One|Many];cbn [snd].
 - destruct Out as (X & -> & Price).
   assert (W:weightV J=2%Z) by (unfold weightV;rewrite Res,One;reflexivity).
   rewrite W in Hi.
   pose proof (one_low z p J (proj1 Size) ltac:(destruct Size as (_ & _ & A);exact A)
     ltac:(rewrite Res;exact One) Ct) as Low.
   assert (Py:p4 y=(4*p4 (p+z))%Z) by (unfold y;rewrite Nat.add_succ_r,fourS;reflexivity).
   split;[apply lin3e53_q3.Fin_fzV|].
   destruct X as [|v];[lia|]. exists v. eexists. split;[lia|]. split;[lia|].
   split;[exact Path|]. right. reflexivity.
 - destruct Out as (X & -> & Price).
   pose proof (tail_top z p J (proj1 Size) Ct ltac:(rewrite Res;exact Many)) as T. fold t y in T.
   change (S (2+y)) with (S (S (S y))) in Price. rewrite !fourS in Price.
   split;[apply finite_after|].
   exists (X-2). eexists. split;[lia|]. split;[lia|]. split;[exact Path|].
   left. eexists. split;[reflexivity|].
   replace (X-2+2) with X by lia.
   unfold died,lin3w_wipe.CHr,lin3e197_span.behind.
   replace (S (S y)-1) with (S y) by lia. replace (6*Lp (S y)+2) with (S (S (6*Lp (S y)))) by lia. reflexivity.
Qed.
