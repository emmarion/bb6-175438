(* lin3xe3_bottom: the fold reading of the LEAN2 rear (markers six P, 3D+12, six (P-1), six (P-2), 3o-12, six (P-3), train P-3 with rest g,
   train P-1 with the fee, word with the saved gap): register E to one, size growth 4P+10. *)
From L3 Require lin3e786_switch lin3k_phi lin3e108_end lin3b1_jump lin3b2_rle lin3e0_fastphi lin3e12_place lin3e105_skel lin3e111_int lin3e111_marg lin3e123_tg lin3e17_val lin3e35_hcr lin3e42_fast lin3e525_tick lin3e573_order lin3e671_law lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e718_object lin3e723_train lin3e93_sweep lin3f23_read lin3f27_link lin3f79_base lin3h97_link lin3i06_rear lin3i24_pair lin3i24_root lin3xe3_num lin3xe3_tow lin3xe3_walk lin3xe3_root lin3x05_one lin3e720_law lin3e720_land.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e35_hcr lin3e105_skel lin3e111_marg lin3e123_tg lin3e227_upper lin3e525_tick lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e718_object lin3e93_sweep lin3f10_guard lin3f23_read lin3f27_link.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
Local Notation LpN := lin3b1_jump.LpN.
Local Notation Lp := lin3k_phi.Lp.
Lemma fine_cost p q :
 128<=p -> q<=limit p -> (1048576*BQ q<=p4 p)%Z.
Proof.
 intros P Q. unfold limit in Q. pose proof (Nat.div_mod p 2 ltac:(lia)). pose proof (Nat.mod_upper_bound p 2 ltac:(lia)). set (x:=(p/2)%nat).
 pose proof (pow4_grow x ltac:(unfold x;lia)) as A.
 change (2^43)%Z with 8796093022208%Z in A.
 pose proof (half_square p) as D. fold x in D.
 pose proof (BQ_poly q) as F.
 assert (L:(Z.of_nat q+2<=100*(Z.of_nat x+2)^2)%Z).
 { assert (T:(4*p+16+1<=10*(x+2))%nat) by (unfold x;lia).
   rewrite Nat.pow_2_r in Q. apply Nat2Z.inj_le in Q. rewrite Nat2Z.inj_mul in Q.
   assert (S1:((Z.of_nat (4*p+16)+1)^2<=(10*(Z.of_nat x+2))^2)%Z)
    by (apply Z.pow_le_mono_l;lia).
   clear A D F. set (z:=Z.of_nat (4*p+16)) in *. nia. }
 assert (B:((Z.of_nat q+2)^4<=(100*(Z.of_nat x+2)^2)^4)%Z)
   by (apply Z.pow_le_mono_l;lia).
 assert (C:(0<=(Z.of_nat x+2)^4)%Z) by (apply Z.pow_nonneg;lia).
 assert (Sq:((8796093022208*(Z.of_nat x+2)^4)*(8796093022208*(Z.of_nat x+2)^4)<=
   2*p4 x*(2*p4 x))%Z) by (apply Z.mul_le_mono_nonneg;lia).
 replace ((100*(Z.of_nat x+2)^2)^4)%Z with
   (100000000*((Z.of_nat x+2)^4*(Z.of_nat x+2)^4))%Z in B by ring.
 replace (2*p4 x*(2*p4 x))%Z with (4*(p4 x*p4 x))%Z in Sq by ring.
 rewrite Z.mul_shuffle0 in Sq. lia.
Qed.
Lemma rejoin_two r X h q s g :
 (1<=r)%Z -> (64<=X)%Z -> (BQ q<=X)%Z -> 2<=q ->
 margin r X KV h q 2 s -> (BQ q<=Z.of_N g)%Z -> (Z.of_N g+17<=224*X)%Z ->
 exists d,vmk s g=Some d /\ margin r X KE h q (rN g) d.
Proof.
 intros R Y D Q F A B.
 destruct (bounds _ _ _ _ _ _ _ R Y D F) as (m & M & H & C).
 destruct F as (F & _). destruct s as [[[j hd] p] I].
 pose proof F as (-> & _ & -> & E).
 assert (J:bres I=2) by (unfold bokP in E;lia).
 destruct (vmk_mgR KV hd q I g m ltac:(lia) M H
     ltac:(rewrite J;change (BQ q<=Z.of_N g)%Z;lia)) as (d & X0 & V & W).
 exists d. split;[exact X0|]. split.
 - eapply vmk_sk;[exact X0|exact F|]. reflexivity.
 - eexists. split;[exact V|]. rewrite J in W |- *.
   change (2*zl d=2*zl (KV,hd,q,I))%Z in W.
   change (zl (KV,hd,q,I)<=r*(m-256*X))%Z in C.
   change (zl d<=r*(m-Z.of_N g-17-32*X))%Z.
   replace (zl d) with (zl (KV,hd,q,I)) by lia.
   refine (Z.le_trans _ _ _ C _). apply Z.mul_le_mono_nonneg_l;lia.
Qed.
Lemma mark_any r X h q b s g :
 (1<=r)%Z -> margin r X KE h q b s -> (BQ q<=X)%Z -> (64<=X)%Z -> 64<=q ->
 (BQ q<=Z.of_N g)%Z -> (Z.of_N g<=64*X)%Z -> exists d,vmk s g=Some d /\ margin r X KE h (S q) (rN g) d.
Proof.
 intros R M A B Q L U. refine (bank_marker r X KE h q b s g R A B Q ltac:(discriminate) M _ U).
 pose proof (BQ_ge q) as Z0. unfold mkGc. destruct b as [|[|[|[|[|b]]]]];lia.
Qed.
Lemma six_at j : Z.of_N (N.of_nat (6*Lp j))=(6*Z.of_N (LpN j))%Z.
Proof. rewrite lin3b1_jump.LpN_eq. lia. Qed.
Lemma six_as j : N.of_nat (6*Lp j)=sixGap j.
Proof. apply N2Z.inj. rewrite six_at,lin3xe3_num.six_val. reflexivity. Qed.
Section Read.
Variables (P:nat) (x:Z).
Hypothesis Big : 976<=P.
Hypothesis Lo : (863*4^Z.of_nat P<=100*x)%Z.
Hypothesis Hi : (1000*x<=8656*4^Z.of_nat P)%Z.
Local Notation o := (lin3xe3_num.overrun P x).
Local Notation A := (Z.to_N (3*(tollL P-x)+14)).
Local Notation E := (N.of_nat (3+Z.to_nat (3*o-13))).
Local Notation g := (Z.to_N (Z.of_N (sixGap (P-1))-4*o+12)).
Definition lead2 : list N := [sixGap P;(A-2)%N;sixGap (P-1);sixGap (P-2);(E-2)%N;sixGap (P-3)].
Lemma lean_shape fee T : trailRuns [sixGap P] (lin3xe3_walk.lean2Rear P x fee T)=trailRuns lead2 (runsA (P-3) (Some g) (runsA (P-1) (Some fee) T)).
Proof.
 unfold lin3xe3_walk.lean2Rear,lin3xe3_walk.lean2Tail,lin3xe3_tow.lean2Runs,lin3xe3_tow.lean2Gs,lead2. cbv zeta.
 change (lin3e24_law.frB (P-1) 0) with (@nil N).
 change (lin3e24_law.frB (P-3) 2) with [N.of_nat (6*Lp (P-3+1)+2);N.of_nat (6*Lp (P-3+2)+2)].
 cbn [rev app List.map]. rewrite !six_as.
 replace (N.of_nat (6*Lp (P-3+2)+2)-2)%N with (sixGap (P-1)) by (rewrite <-six_as;replace (P-3+2) with (P-1) by lia;lia).
 replace (N.of_nat (6*Lp (P-3+1)+2)-2)%N with (sixGap (P-2)) by (rewrite <-six_as;replace (P-3+1) with (P-2) by lia;lia).
 reflexivity.
Qed.
Lemma sizes : let w:=p4 (P-3) in
 (p4 P=64*w /\ 1000000<=w /\ 
 (w<=Z.of_N (sixGap P)<=64*p4 P) /\ (w<=Z.of_N (A-2)<=64*p4 P) /\ (w<=Z.of_N (sixGap (P-1))<=64*p4 P) /\ (w<=Z.of_N (sixGap (P-2))<=64*p4 P) /\
 (w<=Z.of_N (E-2)<=64*p4 P) /\ (w<=Z.of_N (sixGap (P-3))<=64*p4 P) /\ (w<=Z.of_N g<=64*p4 P))%Z /\ rN g=2.
Proof.
 cbv zeta. destruct (lin3xe3_num.scales P Big) as (w & EX & Pw & L0 & L1 & L3).
 pose proof (pow4_L (P-3)) as W3. pose proof (pow4_L (P-2)) as W2. rewrite <-!p4_eq in *. rewrite p4S' in W2,W3.
 assert (Ew:p4 (P-3)=w) by lia.
 assert (W23:p4 (P-2)=(4*p4 (P-3))%Z) by (replace (P-2) with (S (P-3)) by lia;apply p4S').
 rewrite Ew in *. rewrite EX in Lo,Hi.
 pose proof (lin3xe3_num.six_val P) as S0. pose proof (lin3xe3_num.six_val (P-1)) as S1. pose proof (lin3xe3_num.six_val (P-2)) as S2. pose proof (lin3xe3_num.six_val (P-3)) as S3.
 pose proof (lin3e108_end.UKg_gen P ltac:(lia)) as U0.
 pose proof (lin3xe3_num.kap_small P) as K0. rewrite <-lin3xe3_num.toll_U in U0.
 assert (EO:o=(4*(tollL P-x)+12-6*Z.of_N (LpN P))%Z) by (unfold lin3xe3_num.overrun;rewrite S0;reflexivity).
 split.
 - rewrite EX. repeat split;try lia.
 - unfold rN. apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod,Z2N.id by lia. change (Z.of_N 4) with 4%Z.
   pose proof (lin3e111_int.six_res (P-1)) as R. unfold rN in R. apply (f_equal Z.of_nat) in R.
   rewrite N_nat_Z,N2Z.inj_mod in R. change (Z.of_N 4) with 4%Z in R. fold (sixGap (P-1)) in R.
   replace (Z.of_N (sixGap (P-1))-4*o+12)%Z with (Z.of_N (sixGap (P-1))+(3-o)*4)%Z by ring.
   rewrite Z_mod_plus_full. exact R.
Qed.
Theorem read_lean2 mg fee sv q s :
 rOK mg -> lin3h97_link.pairOK P fee sv -> Pnx P+36<=q -> q+8*P+40<=limit P -> frontAt mg P FE q s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\ frontAt (mg+1) (Pnx P) F1 (q+4*P+10) e /\
  forall T,den (trailRuns [sixGap P] (lin3xe3_walk.lean2Rear P x fee (runsB P (Some sv) T))) 0inf=obj (den T 0inf).
Proof.
 intros R0 (([Ya Yb] & Yr) & Pb & Ch & Rb) Q Lim H. set (C:=Pnx P) in *.
 destruct sizes as ((EW & Wb & G1 & G2 & G3 & G4 & G5 & G6 & G7) & Rg). cbv zeta in *.
 set (a2:=(A-2)%N) in *. set (e2:=(E-2)%N) in *. set (gg:=g) in *. set (w:=p4 (P-3)) in *.
 assert (R1:(1<=mg+1)%Z) by (unfold rOK in R0;lia).
 assert (Q64:64<=q) by (unfold C,Pnx in Q;lia).
 assert (Mono:(p4 P<=p4 C)%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold C,Pnx;lia).
 assert (Y1:(64<=p4 C)%Z) by lia.
 assert (Cost:forall j,j<=8*P+40 -> (BQ (q+j)<=w)%Z).
 { intros j J. pose proof (fine_cost P (q+j) ltac:(lia) ltac:(lia)). lia. }
 pose proof (limit_mono P C ltac:(unfold C,Pnx;lia)) as LC.
 unfold frontAt in H. cbn [fK fH] in H.
 pose proof (lift_any mg (p4 P) C _ _ q 3 s R0 (p4_nonneg P) ltac:(unfold C,Pnx in Q|-*;lia) H) as H0.
 replace q with (q+0) in H0 by lia.
 pose proof (Cost 0 ltac:(lia)) as C0.
 destruct (mark_any _ _ _ _ _ _ (sixGap P) R1 H0 ltac:(lia) Y1 ltac:(lia) ltac:(lia) ltac:(lia)) as (s1 & E1 & H1).
 replace (S (q+0)) with (q+1) in H1 by lia. pose proof (Cost 1 ltac:(lia)) as C1.
 destruct (mark_any _ _ _ _ _ _ a2 R1 H1 ltac:(lia) Y1 ltac:(lia) ltac:(lia) ltac:(lia)) as (s2 & E2 & H2).
 replace (S (q+1)) with (q+2) in H2 by lia. pose proof (Cost 2 ltac:(lia)) as C2.
 destruct (mark_any _ _ _ _ _ _ (sixGap (P-1)) R1 H2 ltac:(lia) Y1 ltac:(lia) ltac:(lia) ltac:(lia)) as (s3 & E3 & H3).
 replace (S (q+2)) with (q+3) in H3 by lia. pose proof (Cost 3 ltac:(lia)) as C3.
 destruct (mark_any _ _ _ _ _ _ (sixGap (P-2)) R1 H3 ltac:(lia) Y1 ltac:(lia) ltac:(lia) ltac:(lia)) as (s4 & E4 & H4).
 replace (S (q+3)) with (q+4) in H4 by lia. pose proof (Cost 4 ltac:(lia)) as C4.
 destruct (mark_any _ _ _ _ _ _ e2 R1 H4 ltac:(lia) Y1 ltac:(lia) ltac:(lia) ltac:(lia)) as (s5 & E5 & H5).
 replace (S (q+4)) with (q+5) in H5 by lia. pose proof (Cost 5 ltac:(lia)) as C5.
 destruct (mark_any _ _ _ _ _ _ (sixGap (P-3)) R1 H5 ltac:(lia) Y1 ltac:(lia) ltac:(lia) ltac:(lia)) as (s6 & E6 & H6).
 replace (S (q+5)) with (q+6) in H6 by lia. unfold sixGap in H6. rewrite lin3e111_int.six_res in H6.
 destruct (scale_six (mg+1) C KE 0 (P-3) R1 ltac:(unfold C,Pnx;lia) ltac:(discriminate) ltac:(unfold C,Pnx;lia) (q+6) s6 ltac:(lia) ltac:(lia) H6) as (s7 & E7 & H7).
 replace (q+6+(P-3)) with (q+(P+3)) in H7 by lia. pose proof (Cost (P+3) ltac:(lia)) as C7.
 destruct (bank_end (mg+1) (p4 C) KE 0 (q+(P+3)) s7 gg KV 0 (3+(q+(P+3))) R1 ltac:(lia) Y1 ltac:(lia) ltac:(discriminate) H7 ltac:(lia) ltac:(lia) eq_refl) as (s8 & E8 & H8).
 rewrite Rg in H8. replace (3+(q+(P+3))) with (q+(P+6)) in H8 by lia. pose proof (Cost (P+6) ltac:(lia)) as C8.
 destruct (rejoin_two (mg+1) (p4 C) 0 (q+(P+6)) s8 (sixGap (P-2)) R1 Y1 ltac:(lia) ltac:(lia) H8 ltac:(lia) ltac:(lia)) as (s9 & E9 & H9).
 unfold sixGap in H9. rewrite lin3e111_int.six_res in H9.
 destruct (scale_six (mg+1) C KE 0 (P-2) R1 ltac:(unfold C,Pnx;lia) ltac:(discriminate) ltac:(unfold C,Pnx;lia) (q+(P+6)) s9 ltac:(lia) ltac:(lia) H9) as (s10 & E10 & H10).
 replace (q+(P+6)+(P-2)) with (q+(2*P+4)) in H10 by lia. pose proof (Cost (2*P+4) ltac:(lia)) as C10.
 destruct (bank_end (mg+1) (p4 C) KE 0 (q+(2*P+4)) s10 fee KV 0 (3+(q+(2*P+4))) R1 ltac:(lia) Y1 ltac:(lia) ltac:(discriminate) H10 ltac:(lia) ltac:(fold C in Yb;lia) eq_refl) as (s11 & E11 & H11).
 rewrite Yr in H11. replace (3+(q+(2*P+4))) with (q+(2*P+7)) in H11 by lia.
 pose proof (limit_mono P (2*P+1) ltac:(lia)) as L2.
 assert (WE:lin3e723_train.wideEnough P (q+(2*P+7))) by (unfold lin3e723_train.wideEnough;lia).
 destruct (lin3i24_pair.word_plain (mg+1) P (q+(2*P+7)) s11 sv R1 Ch WE ltac:(lia) Pb H11) as (e & X & K).
 rewrite Rb in K.
 assert (O1:vobj s (OA (lead2++dtsN (P-3)) gg)=Some s8).
 { unfold lead2. fold a2 e2. cbn [vobj app vtrain]. rewrite E1,E2,E3,E4,E5,E6,E7. exact E8. }
 assert (O2:vobj s8 (OA ([]++dtsN (P-1)) fee)=Some s11).
 { replace (P-1) with (S (P-2)) by lia. cbn [vobj app dtsN vtrain]. unfold sixGap in E9. rewrite E9,E10. exact E11. }
 do 2 eexists. exists e.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.full_motionL _ _ _ _ O1)
   (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.full_motionL _ _ _ _ O2) (lin3f79_base.vobjXC_okL _ _ _ X)))|].
 split;[unfold frontAt;cbn [fK fH];replace (q+4*P+10) with (q+(2*P+7)+2*P+3) by lia;exact K|].
 intro T. rewrite lean_shape,(view_unit lead2 (P-3) gg _ ltac:(lia)).
 change (runsA (P-1) (Some fee) (runsB P (Some sv) T)) with (trailRuns [] (runsA (P-1) (Some fee) (runsB P (Some sv) T))).
 rewrite (view_unit [] (P-1) fee _ ltac:(lia)),lin3h97_link.frozen_view. reflexivity.
Qed.
End Read.
Theorem bottom_lean2 k U mg y e : let C:=lin3e671_law.rootDate k in let P:=lin3e223_place.upperP k in
 7<=k -> C mod 4=3 -> lin3xe3_root.lean2Band k -> rOK mg -> Pnx P+36<=y -> y+8*P+40<=limit P -> frontAt mg P FE y e ->
 exists obj len e' y',lin3f79_base.StepOKL e obj len e' /\ frontAt (mg+2) (Pnx P) F1 y' e' /\ y+P+3<=y'<=y+(6*P+18) /\
  den (lin3xe3_root.lean2Bottom k U) 0inf=obj (den (lin3e786_switch.secondOut k C U) 0inf).
Proof.
 intros C P K H (Lo & Hi) R0 Y Lim F.
 destruct (lin3i24_root.third_facts k C K (lin3e671_law.root_date k K) (lin3x05_one.root_large k K) H) as (_ & Pr).
 destruct (read_lean2 P (lin3x05_guard.contact k) (lin3xe3_root.big_up k K) Lo Hi mg _ _ y e R0 Pr Y Lim F) as (obj & len & e' & Run & M & D).
 exists obj,len,e',(y+4*P+10). split;[exact Run|]. split.
 - refine (lin3i06_rear.margin_mono (mg+1) (mg+2) _ _ _ _ _ _ _ (p4_nonneg _) M). unfold rOK in R0. lia.
 - split;[lia|]. exact (D _).
Qed.
