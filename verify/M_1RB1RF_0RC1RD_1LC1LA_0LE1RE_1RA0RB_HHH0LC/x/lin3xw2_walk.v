From BusyCoq Require BB62 Helper Individual62.
From L3 Require lin3e699_pin lin3f01_enter lin3f01_trail.
From L3 Require lin3d31_child lin3e105_skel lin3e111_marg lin3e707_train lin3xs6_z_e714_reserve.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require lin3f11_walk lin3xs6_z_f11_walk.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3d28_dd lin3e12_ret lin3e17_val lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e0_fastphi lin3e108_l1s lin3e35_kap lin3e93_sweep.
From L3 Require Import lin3e707_train lin3e709_render lin3e709_stage lin3e709_walk lin3e707_token lin3e707_cost lin3e108_l1 lin3e12_ret lin3e20_zone lin3d31_child lin3v21_tight lin3e111_marg lin3e714_reserve lin3xs6_z_e714_reserve lin3f10_guard lin3xs6_z_f10_guard lin3f10_body lin3xs6_z_f10_body lin3f10_stage lin3xs6_z_f10_stage lin3f10_cycle lin3xs6_z_f10_cycle lin3f13_dead lin3xs6_z_f13_dead lin3h96_walk lin3xs6_z_h96_walk lin3i03_meter lin3e709_body lin3e331_unit lin3e105_skel lin3e93_sweep.
From L3 Require Import lin3f11_walk lin3xs6_z_f11_walk.
From L3 Require lin3e111_marg lin3xs6_z_f14_child lin3e105_skel.
From L3 Require Import lin3e37_lean lin3e51_wakef lin3e708_shape lin3e213_train lin3e216_room lin3e223_place lin3e136_foldv lin3e731_render lin3e17_law lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
From L3 Require Import lin3xt6_core lin3ya3_z_xt6_core.
From L3 Require lin3xu4_word lin3xs6_z_v07_zero lin3xs6_z_v07_marg lin3ya8_z_xb8_zeron lin3xs6_z_x04_pass lin3i39_walk lin3xs6_z_i39_walk lin3f11_walk lin3xs6_z_f11_walk lin3e126_foldz lin3f12_gap lin3m2_ahalf lin3e77_real lin3e105_skel.
From L3 Require Import lin3xu4_walk lin3ya8_z_xu4_walk.
From L3 Require Import lin3xu9_walk.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Open Scope nat_scope.
Local Notation rN := lin3e105_skel.rN.
Local Notation bneedG := lin3e126_foldz.bneedG.
Local Notation bchkG := lin3e126_foldz.bchkG.
Local Notation margin := lin3xs6_z_e714_reserve.margin.
Local Notation limit := lin3e714_train.limit.
Local Notation leavingM := lin3xs6_z_f11_walk.leavingM.
Local Notation seriesW := lin3f11_walk.seriesW.
From L3 Require Import lin3xw2_room.
From L3 Require lin3f15_child lin3f01_enter lin3xs6_z_v04_frozen lin3xs6_z_x04_pass.

(* lin3xw2_walk: from the finished trail through both frozen words, for any Route (route-free; over the base, no level cap).
   to_word   : series, markers and the gap g, UP TO the short word: the register stands on side b = lastSide f u (K1 digit 1 - x, or KE digit x), residue 0.  (The first half of lin3ya5_walk.drops_walkB, as a part.)
   rung_walk : then the short word with TOO LITTLE room (lin3xw2_room.rungOK) and the older word; the same conclusion as lin3ya5_walk.older_walkB at p = 2 PK + 2 and no dropped marker. *)
Theorem to_word r k x f w0 t u n v vs p os g d0 :
 (p+length vs=2*PK k+2)%nat -> (P0K k+1<=p)%nat ->
 x<=1 -> (x=0 -> f=false) -> rOK r -> (rOK (r+1) /\ (r<=536870911)%Z) -> 3<=k ->
 seriesW k v n t u os -> 4<=u<=P0K k -> 1<=n<=P0K k -> t<=8 -> 64<=w0<=3*PK k+20 ->
 broad k v -> Forall (broad k) vs -> (p4 (P0K k)<=Z.of_N g<=64*p4 (upperP k))%Z -> rN g=0 ->
 phaseX r k x f w0 d0 ->
 let b:=lastSide f u in
 exists qe obj len e1,StepB d0 obj len e1 /\ qe+t=w0+u*(PK k+3)+n+1+length vs+(if b then 0 else 1-x) /\
  (if b then margin (r+1) (p4 (upperP k)) K1 (1-x) qe 0 e1 else margin (r+1) (p4 (upperP k)) KE x qe 0 e1) /\
  (forall R,den (runsL k os (trailRuns (vs++[g]) R)) 0inf=obj (den R 0inf)).
Proof.
 intros Pj Pl X01 Xf R0 (R1 & Rc) K Ser (U4 & Ub) (N1 & Tb) T8 (W0l & W0h) Bv Bvs Bg Res D0.
 destruct (large_scale k K) as (Big & B1 & B2).
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (UPe:upperP k=4*PK k+8) by (unfold upperP,Pnx;lia).
 assert (Mu:u*(PK k+3)<=P0K k*(2*P0K k+5)).
 { rewrite PKe. pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub). lia. }
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (Sq:211*P0K k<=P0K k*P0K k) by (apply Nat.mul_le_mono_r;lia).
 assert (Mv:P0K k*(2*P0K k+5)=2*(P0K k*P0K k)+5*P0K k) by lia.
 assert (Cl:lin3e707_train.ceiling k=16*(P0K k*P0K k)+128*P0K k+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. lia. }
 pose proof (offY_le x f u) as O2.
 destruct (series_walkY r k v n _ u _ x X01 R0 K Ser f w0 d0 W0l ltac:(lia) D0) as (d1 & w1 & xs & obj & len & Step & Lv & W1 & Bx & W0 & Eq).
 set (b:=lastSide f u) in *. 
 assert (Ob:offY x f u=if b then 2-x else 1-x).
 { destruct x as [|[|x]];[|reflexivity|exfalso;clear -X01;lia]. pose proof (Xf eq_refl) as Ef. unfold b,lastSide. rewrite Ef. cbn [offY]. unfold offM. destruct (Nat.even u);reflexivity. }
 rewrite Ob in W0. clear O2.
 assert (Bx2:Forall (broad k) (xs++v::vs)) by (apply Forall_app;split;[exact Bx|constructor;[exact Bv|exact Bvs]]).
 assert (Lx:length (xs++v::vs)=length xs+1+length vs) by (rewrite length_app;cbn [length];lia).
 pose proof (compare_p4 (PK k) (upperP k) ltac:(lia)) as Up.
 pose proof (lin3xs6_z_f14_child.lift_ok r (upperP k) w1 R0 ltac:(lia)) as Lf.
 set (qe:=w1+(length xs+1+length vs)+(if b then 0 else 1)-(if b then 1-x else 0)) in *.
 assert (Qe:qe+t=w0+u*(PK k+3)+n+1+length vs+(if b then 0 else 1-x)) by (unfold qe;clear -W0 W1 X01 Mu4 W0l;destruct b;lia).
 assert (Ent:exists e1,vtrain d1 ((xs++v::vs)++[g])=Some e1 /\
   (if b then margin (r+1) (p4 (upperP k)) K1 (1-x) qe 0 e1 else margin (r+1) (p4 (upperP k)) KE x qe 0 e1)).
 { destruct x as [|[|x]];[| |exfalso;clear -X01;lia];cbn [leavingX] in Lv.
   - destruct (lin3xs6_z_x04_pass.gap_entryM r k b w1 (xs++v::vs) g (p4 (upperP k)) d1 R0 R1 K ltac:(clear -W1 Mu4 Big PKe W0l;lia) ltac:(rewrite Lx;clear -W0 Mu Mv Cl Sq W0h Tb PKe Pj;destruct b;lia) Bx2 Up Lf Bg Lv) as (e1 & V4 & Me).
     exists e1. split;[exact V4|]. rewrite Lx in Me.
     assert (Rs:lin3f12_gap.resM b (xs++v::vs) g=0) by (unfold lin3f12_gap.resM;destruct b;[destruct xs|];exact Res). rewrite Rs in Me.
     unfold qe. destruct b;[replace (w1+(length xs+1+length vs)+0-(1-0)) with (w1+(length xs+1+length vs)-1) by (clear;lia)|rewrite Nat.sub_0_r];exact Me.
   - destruct (lin3xs6_z_i39_walk.gap_entryR r k b w1 (xs++v::vs) g (p4 (upperP k)) d1 R0 R1 K ltac:(clear -W1 Mu4 Big PKe W0l;lia) ltac:(rewrite Lx;clear -W0 Mu Mv Cl Sq W0h Tb PKe Pj;destruct b;lia) Bx2 Up Lf Bg Lv) as (e1 & V4 & Me).
     exists e1. split;[exact V4|]. rewrite Lx in Me.
     assert (Rs:lin3i39_walk.resE b (xs++v::vs) g=0) by (unfold lin3i39_walk.resE;destruct b;[destruct xs|];exact Res). rewrite Rs in Me.
     unfold qe. unfold lin3xs6_z_i39_walk.entryR in Me. destruct b;[replace (w1+(length xs+1+length vs)+0-(1-1)) with (w1+(length xs+1+length vs)+0) by (clear;lia)|rewrite Nat.sub_0_r];exact Me. }
 destruct Ent as (e1 & V4 & Me).
 exists qe. do 2 eexists. exists e1. split;[exact (StepB_trans _ _ _ _ _ _ _ Step (trainB _ _ _ V4))|]. split;[exact Qe|]. split;[exact Me|].
 intro R. cbv beta. rewrite (Eq (trailRuns (vs++[g]) R)),trailRuns_den,markers.
 rewrite (map_app N.to_nat (xs++v::vs) [g]),(map_app N.to_nat vs [g]),(map_app N.to_nat xs (v::vs)),(map_app N.to_nat xs [v]). rewrite !lin3d31_child.trainR_app. reflexivity.
Qed.
Theorem rung_walk r k x f w0 t u n v os g rest G0 d0 :
 x<=1 -> (x=0 -> f=false) -> rOK r -> (rOK (r+1) /\ (r<=536870911)%Z) -> 3<=k ->
 seriesW k v n t u os -> 4<=u<=P0K k -> 1<=n<=P0K k -> t<=8 -> 64<=w0<=3*PK k+20 ->
 broad k v -> (p4 (P0K k)<=Z.of_N g<=64*p4 (upperP k))%Z -> rN g=0 -> rungOK k (lastSide f u) rest -> lin3f15_child.rearPrice k G0 ->
 phaseX r k x f w0 d0 ->
 exists q obj len e,StepB d0 obj len e /\ q+t+x=w0+u*(PK k+3)+n+4*PK k+12+(if lastSide f u then 0 else 1) /\
  margin (r+1) (p4 (upperP k)) KV x q (rN (N.of_nat G0-bneed (2*PK k+3))) e /\
  (forall R Rr,den R 0inf=lin3m2_ahalf.WOv (2*PK k+3) *> [S0]^^rest *> den (lin3f01_enter.olderRuns k G0 Rr) 0inf ->
    den (runsL k os (trailRuns ([]++[g]) R)) 0inf=obj (den Rr 0inf)).
Proof.
 intros X01 Xf R0 R1 K Ser (U4 & Ub) (N1 & Tb) T8 (W0l & W0h) Bv Bg Res RO RP D0.
 destruct (large_scale k K) as (Big & B1 & B2). assert (PKe:PK k=2*P0K k+2) by reflexivity.
 destruct (to_word r k x f w0 t u n v [] (2*PK k+2) os g d0 ltac:(cbn [length];lia) ltac:(lia) X01 Xf R0 R1 K Ser (conj U4 Ub) (conj N1 Tb) T8 (conj W0l W0h) Bv (Forall_nil _) Bg Res D0)
  as (qe & o1 & l1 & e1 & S1 & Qe & Me & Eq). cbv zeta in Qe,Me. cbn [length] in Qe. set (b:=lastSide f u) in *.
 assert (Mu:u*(PK k+3)<=P0K k*(2*P0K k+5)) by (rewrite PKe;pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub);lia).
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (Sq:211*P0K k<=P0K k*P0K k) by (apply Nat.mul_le_mono_r;lia).
 assert (Mv:P0K k*(2*P0K k+5)=2*(P0K k*P0K k)+5*P0K k) by lia.
 assert (Cl:lin3e707_train.ceiling k=16*(P0K k*P0K k)+128*P0K k+256) by (unfold lin3e707_train.ceiling;rewrite Nat.pow_2_r;lia).
 assert (B3:(if b then 0 else 1-x)<=1) by (destruct b;lia).
 destruct (rung_read (r+1) k b x qe e1 rest G0 X01 (proj1 R1) K RO RP ltac:(lia) ltac:(lia) Me) as (o2 & l2 & a & S2 & Ma & Tp2).
 exists (qe+2*(2*PK k+2)+6+(if b then 1-x else 1)). do 2 eexists. exists a. split;[exact (StepB_trans _ _ _ _ _ _ _ S1 S2)|].
 split;[clear -Qe X01;destruct b;lia|]. split;[exact Ma|].
 intros R Rr HR. cbv beta. rewrite (Eq R),HR,Tp2,lin3f01_enter.older_runs. reflexivity.
Qed.
