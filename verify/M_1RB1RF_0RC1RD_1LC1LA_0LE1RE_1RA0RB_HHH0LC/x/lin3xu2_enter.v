(* lin3xu2_enter: how a climber with price x > AP P comes to `highSlot`: it drops the marker of the last saved gap, the fresh register of size P stands
   in front of the slot marker with x cells left, drops the six-gap marker 6L_P + 2, and crosses the slot marker with size P - 1.
   Same steps and same landing premise (LandG at size K = P - 1) as the lean law's walk (lin3e108_l1s.lean_chainG). Any residue class cl, no route.
   Also: `windowed` from a residue (root scale and row-three scale). *)
From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e0_fastphi lin3xt9_core lin3xt9_inst lin3e38_win lin3e40_w4 lin3s3_fdesc lin3exk_contact lin3e16_turn.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3r19_jump lin3b2_rle lin3s3_ret lin3d25_train lin3d28_dd lin3s7_blk lin3e9_unit lin3e9_inv lin3e12_ret lin3e15_ucls lin3e17_law lin3e17_val lin3e20_zone lin3e20_asc lin3e24_end lin3e24_law lin3e108_end.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e28_merge lin3e35_kap lin3e35_cst lin3e35_size lin3e38_sz lin3e38_lvl lin3e38_k2 lin3e772_index lin3e774_residue lin3e774_clock lin3e525_tick lin3e775_drop lin3e775_base lin3e775_seed lin3xu2_seed lin3xu2_core.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR.

Lemma windowed_residue P h x c : digits P h (lowStart P x) -> x mod mZ h=c ->
 mwin false P h h (Z.to_N (chargeAt P c mod scale (S (S h))))=true -> windowed P h x.
Proof.
 intros D R W. split;[exact D|].
 assert (M4:scale (S (S h))=4*mZ h) by (rewrite scaleS;reflexivity).
 pose proof (mZ_pos h) as Pm. pose proof (Z.div_mod x (mZ h) ltac:(lia)) as E. rewrite R in E.
 replace (chargeAt P x) with (chargeAt P c+x/mZ h*scale (S (S h))) by (unfold chargeAt;rewrite M4;lia).
 rewrite Z.mod_add by (rewrite M4;lia). exact W.
Qed.
Lemma windowed_root k x : (3<=k)%nat -> x mod mZ (k+5)=c2K k -> windowed (lin3e38_lvl.PL k 1) (k+5) x.
Proof.
 intros K R. apply (windowed_residue _ _ _ (c2K k));[|exact R|exact (lin3e38_win.mwin2_K k K)].
 exact (proj1 (lin3exk_contact.root_shift k x 24 K R)).
Qed.
Lemma windowed_three k x : (3<=k)%nat -> x mod mZ (k+9)=lin3e40_w4.c4h k -> windowed (lin3e38_lvl.PL k 3) (k+9) x.
Proof.
 intros K R. apply (windowed_residue _ _ _ (lin3e40_w4.c4h k));[|exact R|exact (lin3e40_w4.mwin4_K k K)].
 exact (proj1 (seed_shift k x 24 K R)).
Qed.

(* the climber in front of the last saved marker: price x = what is left of the gap *)
Theorem enter_high cl P s n G x :
 RegSz P -> uOK cl=true -> URun cl -> (ue cl<=4096)%N -> (s<=2*LpN (S P))%N -> Z.of_N G-Z.of_N (bOf (S P) s)=x -> 0<=x ->
 0<=UKg (P-1)-UKg P+x -> LandG cl (P-1) (Z.to_N (UKg (P-1)-UKg P+x)) -> 
 exists a b,highSlot P x a b (sixGap P-ue cl) /\
 forall l rr,cfgR l (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> [S1]^^6 *> [S0]^^(N.to_nat (sixGap P)) *> trainR (map N.to_nat (dtsN P)) rr) -[tm]->*
  pos (P-1) a b (sixGap P-ue cl) P (ls l (btoks [N.of_nat (6*Lp P+2);(6+3*s+n)%N])) rr.
Proof.
 intros Rg Ok Run Small Hs Ex X0 R0 Land.
 pose proof (proj1 Rg) as Big. pose proof (lin3e767_cross.ample P Rg) as Am.
 set (K:=(P-1)%nat) in *. assert (EP:P=S K) by (unfold K;lia).
 pose proof (UKg_C P) as UC. rewrite (UoN_R P Rg),(KdC_R P Rg) in UC.
 pose proof (UKg_gen K ltac:(lia)) as UK0. change (lin3e9_inv.kap K) with (kapG 3 K) in UK0.
 pose proof (KR_UKg K ltac:(lia)) as KK. pose proof (KR_KU K ltac:(lia)) as KU0. pose proof (KR_R P Rg) as KP.
 pose proof (LpN_Z P) as LP. fold (scale (S P)) in LP. rewrite scaleS in LP. pose proof (LpN_S K) as LS. rewrite <-EP in LS.
 pose proof (kapG_le 3 K) as K3. pose proof (LpN_lin P) as Lin.
 assert (Six:Z.of_N (sixGap P)=6*Z.of_N (LpN P)) by (unfold sixGap;rewrite lin3e0_fastphi.LpF_eq;lia).
 set (G1:=(G-bOf (S P) s)%N). assert (EG:Z.of_N G1=x) by (unfold G1;lia).
 destruct (fresh_gap K G1 (UKg P-x) ltac:(lia) ltac:(rewrite <-EP;lia) ltac:(lia)) as [Hb Er]. rewrite <-EP in Hb,Er.
 replace (UKg K-UKg P+x) with (Z.of_N (G1-bOf P (freshN P))) in Land by lia. rewrite N2Z.id in Land.
 destruct Land as (u & hb & HL).
 assert (Unit:let s':=exSG cl K u hb in let n':=exNG cl K u hb in forall l rr,(s'<=2*LpN (S K))%N /\ (65<=n')%N /\
   3*Z.of_N s'+Z.of_N n'+3*(UKg K-(UKg P-x))=KU K /\ Z.of_N (bOf (S K) s')+Z.of_N (ue cl)-4=KR K-4*(UKg K-(UKg P-x)) /\
   cfgR l 2 (enc (phiO P (N.to_nat (freshN P)))) (tc t1 *> [S0]^^(N.to_nat G1) *> [S1]^^6 *> [S0]^^(N.to_nat (sixGap P)) *> rr) -[tm]->*
   cfgR (ls l [2;N.to_nat (N.of_nat (6*Lp P+2))]%nat) (N.to_nat n') (enc (phiO P (N.to_nat s'))) (tc t1 *> [S0]^^(N.to_nat (sixGap P-ue cl)) *> rr)).
 { intros s' n' l rr. pose proof (eG_unit_w cl Ok Run K ltac:(lia) (freshN P) 2 G1 (sixGap P) l rr u hb) as Go.
   rewrite <-EP in Go. specialize (Go (fresh_le P) Hb HL Am). cbv zeta in Go. rewrite Er in Go. rewrite <-EP.
   destruct Go as (A1 & A2 & A3 & A4 & Go). split;[exact A1|]. split;[exact A2|]. split;[exact A3|]. split;[exact A4|].
   replace (N.to_nat (N.of_nat (6*Lp P+2))) with (6+3*N.to_nat (freshN P)+N.to_nat 2)%nat by (pose proof (fresh_block P);lia). exact Go. }
 cbv zeta in Unit.
 destruct (Unit 0inf 0inf) as (A1 & A2 & A3 & A4 & _).
 set (a:=exSG cl K u hb) in *. set (b:=exNG cl K u hb) in *.
 assert (EA:lowAim K a (sixGap P-ue cl)=lowStart P x+2*scale (S P)).
 { unfold lowAim,lowStart,chargeAt. rewrite (low_correction K ltac:(lia)),(scaleS P). lia. }
 assert (EB:label a b=KR P-3*x+6) by (unfold label;lia).
 pose proof (LpN_S K) as LK. pose proof (kapG_le 3 P) as K3P.
 exists a,b. split.
 - unfold highSlot. fold K. split;[lia|]. split;[rewrite EP;exact A1|]. split;[unfold lowStart,chargeAt;rewrite (scaleS P);lia|exact (conj EA EB)].
 - intros l rr.
   pose proof (flevel_bOf (S P) s G ltac:(lia) ltac:(lia)) as Ef.
   destruct (lin3s3_fdesc.flevel_spec (S P) t1 s G _ l (N.to_nat n) ([S1]^^6 *> [S0]^^(N.to_nat (sixGap P)) *> trainR (map N.to_nat (dtsN P)) rr)
      (or_intror eq_refl) ltac:(lia) Hs Ef) as (_ & R1).
   eapply evstep_trans;[exact R1|]. replace (S P-1)%nat with P by lia. fold G1.
   destruct (Unit (ls l [2;6+3*N.to_nat s+N.to_nat n]%nat) (trainR (map N.to_nat (dtsN P)) rr)) as (_ & _ & _ & _ & Go).
   unfold pos. rewrite <-EP. change (btoks [N.of_nat (6*Lp P+2);(6+3*s+n)%N]) with ([2;N.to_nat (N.of_nat (6*Lp P+2))]++btoks [(6+3*s+n)%N])%nat.
   rewrite ls_app3. cbn [btoks flat_map app]. replace (N.to_nat (6+3*s+n)) with (6+3*N.to_nat s+N.to_nat n)%nat by lia.
   replace (N.to_nat (freshN P)) with (2*Lp P-2)%nat in Go by (pose proof (fresh_block P);lia).
   exact Go.
Qed.
