(* 4 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 d44_to_e24_end_p1 e103_to_xv8_ftr e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound
 e12_to_e17_bval e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie e232_to_e493_land e239_to_e506_start e259_to_i38_budget
 e26_to_e485_digits e27_to_xv8_fall e305_to_e311_small e30_to_e40_chk e313_to_e593_input e343_to_e695_law e38_to_e579_speed e39_to_e365_tight
 e39_to_w08_pow e445_to_i49_final e448_to_f23_slots e491_to_e706_join e499_to_e512_hit e516_to_e715_compare e51_to_e93_frz e547_to_h17_limit
 e565_to_exv_law e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear e697_to_h22_four e714_to_x04_gap e725_space_to_space e734_to_x03_tape
 e741_to_v11_wordall e766_to_xt2_walk e774_to_xf2_cut e83_to_e89_tokj e84_to_e714_step exi_to_exk_root exv_to_exv_rows f14_to_v16_word f17_to_h93_rows
 f56_to_xe5_cut i03_to_v13_slot i03_to_zf0_contact v18_to_xf4_cut w14_to_xf5_mark w22_to_xh1_guard.
From L3 Require lin3xf5_scan.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3exv_edge.
(* What the exact identity of lin3exv_rows gives, for every level k and every row.
   linked k i x x' : the identity between a value x at scale 4^PL k (S i) (i = 0: the root row; i = j+1: row j+2) and the value x' of the next row's
   marker 0. *)
Import List lin3e20_zone lin3e27_geo lin3e38_lvl lin3e38_k2 lin3e38_fin lin3e39_inst lin3e40_w4 lin3e41_tow lin3e83_law lin3e223_place
 lin3e257_measured lin3e504_hist lin3e547_product lin3e555_order lin3e573_order lin3e9_unit lin3w11_mass lin3w11_rows lin3exv_law lin3exv_rows.
Local Open Scope Z_scope.
Local Opaque lamT kapT.
Local Notation Xk k i := (4^Z.of_nat (PL k (S i))).
Definition linked k i x x' : Prop :=
 0<=(lamT i-1)*x+kapT k i /\ mm (lamT i)^3*((lamT (S i)-1)*x'+kapT k (S i))=Sp (lamT i)*Gr (lamT i) (Xk k i)*((lamT i-1)*x+kapT k i).
Definition below k i : Z := 65*4^Z.of_nat (PL k i).
Lemma gain_nn l u i : 2<=l -> 0<=gainAt l u i.
Proof. intro L. unfold gainAt,muL. apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia. Qed.
Theorem row_linked k j d r d' r' t : (6<=k)%nat -> isRow k j d r -> isRow k (S j) d' r' -> (3<=t)%nat ->
 linked k (S j) (valueAt d r (4*t) (2*t)) (valueAt d' r' (t-3) 0).
Proof.
 intros K R R' T. split.
 - rewrite (row_mass_at k j d r (4*t)%nat (2*t)%nat R ltac:(lia)). apply Z.mul_nonneg_nonneg;[apply gain_nn,lamT_ge|exact (Z.lt_le_incl _ _ (massR_pos k j ltac:(lia)))].
 - pose proof (four_exact k j d r d' r' t K R R' T) as H. cbv zeta in H. rewrite (proj1 (proj2 (proj2 (proj2 R)))) in H. exact H.
Qed.
Theorem root_linked k d' r' t : (6<=k)%nat -> isRow k 0 d' r' -> (3<=t)%nat ->
 linked k 0 (valueAt (lowD k 3) (due k 0) (4*t-1) (2*t)) (valueAt d' r' (t-3) 0).
Proof.
 intros K R' T. split.
 - rewrite (root_mass_at k (4*t-1)%nat (2*t)%nat K ltac:(lia)). apply Z.mul_nonneg_nonneg;[apply gain_nn,lamT_ge|]. unfold startMass.
   pose proof (lin3w13_rootg.due_nn k K). pose proof (lin3w13_rootg.kap_nn k K). unfold vL. change lam2 with 68317413376. lia.
 - exact (root_four_exact k d' r' t K R' T).
Qed.
Section Bounds.
Variables (k i:nat) (x x':Z).
Hypothesis K : (6<=k)%nat.
Hypothesis Lk : linked k i x x'.
Local Notation X := (Xk k i).
Local Notation E := (below k i).
Local Notation m := (mm (lamT i)).
Lemma sides : m<=X /\ (0<=kapT k i<=(lamT i-1)*E) /\ (0<=kapT k (S i)<=(m*m-1)*(65*X)) /\ m^3*((m*m-1)*x'+kapT k (S i))=Sp (lamT i)*Gr (lamT i) X*((lamT i-1)*x+kapT k i).
Proof.
 split;[|split;[exact (kap_small k i K)|split]].
 - refine (Z.le_trans _ _ _ (mm_small k i K) _). rewrite size_S. assert (1<=4^Z.of_nat (PL k i)) by (apply (Z.pow_le_mono_r 4 0);lia).
   set (y:=4^Z.of_nat (PL k i)) in *. clearbody y. replace (y^4) with (y*(y*(y*y))) by ring. assert (1<=y*(y*y)) by nia. nia.
 - rewrite <-lam_S. exact (kap_small k (S i) K).
 - rewrite <-lam_S. exact (proj2 Lk).
Qed.
Lemma below_nn : 0<=E.
Proof. unfold below. apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]. Qed.
Lemma below_small : 1000000*E<=X.
Proof.
 unfold below. rewrite size_S. assert (A:4^976<=4^Z.of_nat (PL k i)) by (apply Z.pow_le_mono_r;[lia|pose proof (proj1 (regPL k i ltac:(lia)));lia]).
 assert (1000000<=4^976) by (vm_compute;discriminate). set (y:=4^Z.of_nat (PL k i)) in *. assert (B:1000000<=y) by lia. clearbody y. clear A.
 replace (y^4) with (y*(y*(y*y))) by ring. assert (1000000<=y*(y*y)) by nia. nia.
Qed.
(* The identity with its error: x' is 4 (X'/X) x, X' = 65536 X^4, up to a factor between 1-2/m and 1 and the two offsets *)
Theorem four_between : (m-2)*(262144*X^3)*x<=m*(x'+65*X) /\ x'<=262144*X^3*(x+E).
Proof.
 destruct sides as (A & B & C & D). pose proof (lam_big i) as L. split.
 - exact (four_least _ _ _ _ _ _ _ _ L A B C (proj1 Lk) D).
 - exact (four_most _ _ _ _ _ _ _ _ L A B C (proj1 Lk) D below_nn).
Qed.
(* it is not exactly four: strictly below *)

Theorem next_cap c : 0<=c -> x<=c*X -> 1000000*x'<=(4000000*c+4)*4^Z.of_nat (PL k (S (S i))).
Proof.
 intros C0 H. destruct four_between as (_ & U). pose proof below_small as S0. rewrite (size_S k (S i)).
 assert (Y:0<=262144*X^3) by (apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg,Z.pow_nonneg;lia]).
 replace ((4000000*c+4)*(65536*X^4)) with (262144*X^3*(1000000*(c*X)+X)) by ring.
 apply Z.le_trans with (262144*X^3*(1000000*(x+E)));[lia|]. apply Z.mul_le_mono_nonneg_l;lia.
Qed.
Theorem next_quarter : 4*x<=X -> x'<=2*4^Z.of_nat (PL k (S (S i))).
Proof.
 intros H. destruct four_between as (_ & U). pose proof below_small as S0. pose proof below_nn as S1. rewrite (size_S k (S i)).
 assert (Y:0<=262144*X^3) by (apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg,Z.pow_nonneg;lia]).
 assert (A:262144*X^3*(4*(x+E))<=262144*X^3*(2*X)) by (apply Z.mul_le_mono_nonneg_l;lia).
 replace (65536*X^4) with (65536*X^3*X) by ring. lia.
Qed.
End Bounds.
(* One date earlier everything at markers 0 and 1 is small, whatever the value at the date (up to 64 X) *)
Theorem before_small k j d r h : (6<=k)%nat -> isRow k j d r -> (2<=h)%nat -> valueAt d r h 0<=64*4^Z.of_nat (dP d) ->
 valueAt d r (h-1) 0<=4^Z.of_nat (dP d) /\ valueAt d r (h-1) 1<=4^Z.of_nat (dP d).
Proof.
 intros K R H V. pose proof (row_mass_at k j d r h 0 R ltac:(lia)) as E0. pose proof (row_mass_at k j d r (h-1) 0 R ltac:(lia)) as E1. pose proof (row_mass_at k j d r (h-1) 1 R ltac:(lia)) as E2.
 pose proof (kap_small k (S j) K) as Kp. pose proof (below_small k j K) as Bs. unfold below in Bs.
 destruct R as (_ & _ & _ & Ep & _). rewrite Ep in V|-*. pose proof (lam_big (S j)) as L. change (2^20) with 1048576 in L.
 rewrite gain_base in E0,E1. unfold gainAt in E2. replace (h-1-1)%nat with (h-2)%nat in E2 by (clear - H L;lia). change (Z.of_nat 1) with 1 in E2. rewrite Z.pow_1_r in E2.
 replace (Z.of_nat h) with (Z.succ (Z.succ (Z.of_nat (h-2)))) in E0 by lia. replace (Z.of_nat (h-1)) with (Z.succ (Z.of_nat (h-2))) in E1 by lia.
 rewrite (Z.pow_succ_r _ (Z.succ (Z.of_nat (h-2)))) in E0 by (clear - L;lia). rewrite (Z.pow_succ_r _ (Z.of_nat (h-2))) in E0,E1 by lia. unfold muL in E2.
 assert (Kx:kapT k (S j)<=(lamT (S j)-1)*4^Z.of_nat (PL k (S (S j)))).
 { refine (Z.le_trans _ _ _ (proj2 Kp) _). apply Z.mul_le_mono_nonneg_l;[(clear - L;lia)|]. rewrite (size_S k (S j)).
   assert (1<=4^Z.of_nat (PL k (S j))) by (apply (Z.pow_le_mono_r 4 0);lia). set (y:=4^Z.of_nat (PL k (S j))) in *. clearbody y. replace (y^4) with (y*(y*(y*y))) by ring. assert (1<=y*(y*y)) by (clear - H0 L;nia). clear - E0 H0 H1 Kp L;nia. }
 assert (X0:0<4^Z.of_nat (PL k (S (S j)))) by (apply Z.pow_pos_nonneg;lia).
 revert V E0 E1 E2 Kx Kp L X0. generalize (valueAt d r h 0) (valueAt d r (h-1) 0) (valueAt d r (h-1) 1) (4^Z.of_nat (PL k (S (S j)))) (kapT k (S j)) (lamT (S j)) (lamT (S j)^Z.of_nat (h-2)) (massR k j).
 clear. intros v0 v1 v2 X kp l g M V E0 E1 E2 Kx (Kp & _) L X0.
 assert (A:l*(l*(g*M))<=(l-1)*(65*X)) by (replace (l*(l*(g*M))) with (l*(l*g)*M) by ring;rewrite <-E0;nia).
 assert (B:l*(g*M)<=65*X) by nia.
 assert (C:l*(4*(g*M))<=260*X) by lia.
 split.
 - assert (D:(l-1)*v1<=65*X) by (replace (l*g*M) with (l*(g*M)) in E1 by ring;lia). clear - C E1 Kp Kx L X0;nia.
 - assert (D:(l-1)*v2<=4*(65*X)) by (replace ((4*l-3)*g*M) with (4*(l*(g*M))-3*(g*M)) in E2 by ring;assert (0<=g*M \/ g*M<0) by lia;nia). nia.
Qed.
(* The extra visit has two cases and no gap: marker 0 saved, or gone with everything a gone row needs *)
Definition spentMark d r h : Prop :=
 AP (dP d)<valueAt d r h 0 /\ valueAt d r h 0<=64*4^Z.of_nat (dP d) /\ 2*valueAt d r (h-1) 0<=11*4^Z.of_nat (dP d) /\ 2*valueAt d r (h-1) 1<=11*4^Z.of_nat (dP d).
Theorem extra_total k i x d r h : (6<=k)%nat -> isRow k i d r -> (2<=h)%nat -> linked k i x (valueAt d r h 0) -> x<=15*4^Z.of_nat (PL k (S i)) ->
 valueAt d r h 0<=AP (dP d) \/ spentMark d r h.
Proof.
 intros K R H Lk C. pose proof (next_cap k i x _ K Lk 15 ltac:(lia) C) as U. pose proof (proj1 (proj2 (proj2 (proj2 R)))) as Ep.
 assert (X0:0<4^Z.of_nat (PL k (S (S i)))) by (apply Z.pow_pos_nonneg;lia).
 assert (V:valueAt d r h 0<=64*4^Z.of_nat (dP d)) by (rewrite Ep;(clear - U;lia)).
 destruct (before_small k i d r h K R H V) as (A & B). rewrite <-Ep in X0.
 destruct (Z.le_gt_cases (valueAt d r h 0) (AP (dP d))) as [S0|G];[left;exact S0|right]. unfold spentMark. lia.
Qed.
End lin3exv_edge.

Module lin3xt2_read.
(* The reading of the lean rear, any drop scale K, any big slot gap G, contact AP < x <= 10.66 X (X = 4^P).
   No fee behind the rest gap.  No word (C = 0 mod 4): front FV, size + P+5.  A word (C = 2 mod 4): front F1, size + 3P+9.
   The register may arrive with front FE at size q or with front FV at size S q (the two ends of lin3v13_scan.rewind_v), and both are read alike. lin3x29_debris.bottom_lean is the same for the line, with K = P-1 only. *)
Import lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e35_hcr lin3e105_skel lin3e111_marg lin3e123_tg lin3e227_upper lin3e525_tick
 lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e718_object lin3e93_sweep lin3f10_guard lin3f23_read lin3f27_link lin3h97_link
 lin3i03_meter lin3i42_link.
Local Notation Lp := lin3k_phi.Lp.
Local Notation endRes := lin3exi_bottom.endRes.
Local Opaque p4 BQ.
Section Read.
Variables (P K:nat) (x:Z).
Hypothesis Big : 976<=P.
Hypothesis Lo : (3*lin3e227_upper.tollL P-3*x<=8*4^Z.of_nat P+100*Z.of_nat P)%Z.
Hypothesis Hi : (100*x<=1066*4^Z.of_nat P)%Z.
Hypothesis KP : 1<=K<P.
Hypothesis Dk : (0<=lin3e108_end.UKg K-(lin3e108_end.UKg P-x))%Z.
Local Notation D := (tollL P-x)%Z.
Local Notation t := (Z.to_N (3*D+14)).
Local Notation leadU := (lin3exi_bottom.leadU P K x).
Definition tailGs : list N := lin3e108_l1.leanGs K (P-K-1) t.
Lemma low_k : P<=K+5.
Proof. exact (lin3exi_bottom.k_low P K x Big Hi KP Dk). Qed.
Lemma tail_ok : Forall (fun h=>(p4 (P-10)<=Z.of_N h<=64*p4 P)%Z) tailGs /\ length tailGs=P-K+1 /\ (forall b,endRes b tailGs=2).
Proof.
 pose proof low_k as KL. destruct (lin3exi_bottom.size_facts P Big) as (w & E & Ew & Wp & T1 & T2 & _). rewrite <-p4_eq in Lo,Hi.
 unfold tailGs,lin3e108_l1.leanGs. split;[|split].
 - apply Forall_app. split.
   + rewrite Forall_map. apply Forall_rev. unfold lin3e24_law.frB. rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I.
     replace (N.of_nat (6*Lp (K+i)+2)-2)%N with (sixGap (K+i)) by (rewrite <-lin3xe3_bottom.six_as;lia). exact (lin3exi_bottom.six_rng P (K+i) Big ltac:(clear - I KL KP;lia) ltac:(clear - I KP;lia)).
   + constructor;[rewrite <-Ew;lia|]. constructor;[|constructor]. rewrite lin3xe3_bottom.six_as. exact (lin3exi_bottom.six_rng P K Big ltac:(lia) ltac:(lia)).
 - rewrite length_app,length_map,length_rev. unfold lin3e24_law.frB. rewrite length_map,length_seq. cbn [length]. lia.
 - intro b. rewrite (app_assoc _ [_] [_]:_ ++ [(t-2)%N;N.of_nat (6*Lp K)]=_). rewrite lin3exi_bottom.endRes_snoc,lin3xe3_bottom.six_as. exact (lin3e111_int.six_res K).
Qed.
Variable (G:N).
Hypothesis KRb : (4^Z.of_nat P<=lin3e9_unit.KR P)%Z.
Hypothesis Gl : (lin3e9_unit.KR P+tollL P<=Z.of_N G)%Z.
Hypothesis Gh : (Z.of_N G<=64*p4 (Pnx P))%Z.
Local Notation g := (Z.to_N (Z.of_N G-4*D-12)).
Lemma rest_even : (p4 (P-10)<=Z.of_N g<=64*p4 (Pnx P))%Z /\ rN g=rN G.
Proof.
 destruct (lin3exi_bottom.size_facts P Big) as (w & E & Ew & Wp & T1 & T2 & S0). rewrite <-p4_eq in Lo,Hi,KRb. rewrite <-Ew.
 split;[lia|]. unfold rN. apply Nat2Z.inj. rewrite !N_nat_Z,!N2Z.inj_mod,Z2N.id by lia. change (Z.of_N 4) with 4%Z.
 replace (Z.of_N G-4*D-12)%Z with (Z.of_N G+(-D-3)*4)%Z by ring. apply Z_mod_plus_full.
Qed.
Lemma shape_even b T : trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K None b T)=trailRuns leadU (runsA K (Some g) (runsB P b T)).
Proof. reflexivity. Qed.
(* the register arrives before the first six gap *)
Definition arrives mg q s : Prop := stateG mg P (FE,3) q s \/ stateG mg P (FV,3) (S q) s.
Theorem read_lead mg q s : rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P -> arrives mg q s ->
 exists e,vobj s (OA (leadU++dtsN K) g)=Some e /\ margin (mg+1) (p4 (Pnx P)) KV 1 (q+P+5) (rN G) e.
Proof.
 intros R0 R1 Q Lim H. set (C:=Pnx P) in *.
 destruct (lin3exi_bottom.size_facts P Big) as (w & EW & Ew & Wp & _). destruct tail_ok as (Fl & Ll & Lr). destruct rest_even as (Gg & Rg). pose proof low_k as KL.
 rewrite <-Ew in Fl,Gg. fold C in Gg. set (gg:=g) in *.
 assert (R:(1<=mg+1)%Z) by (unfold rOK in R1;lia).
 assert (Q64:64<=q) by (unfold C,Pnx in Q;lia).
 assert (Mono:(p4 P<=p4 C)%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold C,Pnx;lia).
 assert (Y1:(64<=p4 C)%Z) by lia.
 assert (Cost:forall j,j<=3*P+12 -> (BQ (q+j)<=w)%Z).
 { intros j J. pose proof (lin3xe3_bottom.fine_cost P (q+j) ltac:(lia) ltac:(lia)). lia. }
 pose proof (limit_mono P C ltac:(unfold C,Pnx;(clear - Big C Gg KP Wp gg;lia))) as LC.
 pose proof (lin3exi_bottom.six_rng P P Big ltac:(lia) (le_n _)) as S1. rewrite <-Ew in S1.
 pose proof (Cost 0 ltac:(clear - Big C Gg KP Wp gg;lia)) as C0. rewrite Nat.add_0_r in C0. pose proof (Cost 1 ltac:(lia)) as C1. rewrite Nat.add_1_r in C1.
 assert (Mk:exists a,vmk s (sixGap P)=Some a /\ margin (mg+1) (p4 C) KE 1 (S q) 2 a).
 { destruct H as [H|H];unfold stateG in H;cbn [fst snd fK sH] in H.
   - pose proof (lift_any mg (p4 P) C KE 1 q 3 s R0 (p4_nonneg P) ltac:(unfold C,Pnx in Q|-*;(clear - Q;lia)) H) as H1.
     destruct (lin3xe3_bottom.mark_any (mg+1) (p4 C) 1 q 3 s (sixGap P) R H1 ltac:(lia) Y1 Q64 ltac:(lia) ltac:(lia)) as (a & E & V).
     unfold sixGap in V. rewrite lin3e111_int.six_res in V. exists a. exact (conj E V).
   - pose proof (lift_any mg (p4 P) C KV 1 (S q) 3 s R0 (p4_nonneg P) ltac:(unfold C,Pnx in Q|-*;lia) H) as H1.
     destruct (lin3v13_slot.rejoin_any (mg+1) (p4 C) 1 (S q) s (sixGap P) R Y1 ltac:(clear - Big C C1 EW KP Mono Wp;lia) ltac:(clear - Q64;lia) H1 ltac:(clear - Big C C1 Gg KP S1 Wp gg;lia) ltac:(clear - Big C EW KP Mono S1 Wp;lia)) as (a & E & V).
     unfold sixGap in V. rewrite lin3e111_int.six_res in V. exists a. exact (conj E V). }
 destruct Mk as (a & E0 & H0).
 destruct (lin3exi_bottom.marks (mg+1) (p4 C) 1 w tailGs R Y1 ltac:(clear - Big C EW KP Mono Wp;lia)
   ltac:(eapply Forall_impl;[|exact Fl];cbv beta;intros;(clear - Big C Gg H1 KP Mono Wp gg;lia)) (S q) 2 a ltac:(clear - Q64;lia) ltac:(intros j J;replace (S q+j) with (q+S j) by (clear;lia);apply Cost;(clear - Big C Gg J KL KP Ll Wp gg;lia)) H0) as (s1 & E1 & H1).
 rewrite Ll,Lr in H1.
 destruct (scale_six (mg+1) C KE 1 K R ltac:(unfold C,Pnx;(clear - Big C Gg KP Wp gg;lia)) ltac:(discriminate) ltac:(unfold C,Pnx;(clear - Big C Gg KP Wp gg;lia)) (S q+(P-K+1)) s1 ltac:(clear - Big C Gg KP Q64 Wp gg;lia) ltac:(clear - Big C Gg KP LC Lim Wp gg;lia) H1) as (s2 & E2 & H2).
 replace (S q+(P-K+1)+K) with (q+(P+2)) in H2 by lia. pose proof (Cost (P+2) ltac:(lia)) as C2.
 destruct (bank_end (mg+1) (p4 C) KE 1 (q+(P+2)) s2 gg KV 1 (3+(q+(P+2))) R ltac:(clear - Big C C2 EW KP Mono Wp;lia) Y1 ltac:(clear - Big C Gg KP Q64 Wp gg;lia) ltac:(discriminate) H2 ltac:(clear - Big C C2 Gg KP Wp gg;lia) ltac:(clear - C Gg gg;lia) eq_refl) as (s3 & E3 & H3).
 rewrite Rg in H3. replace (3+(q+(P+2))) with (q+P+5) in H3 by (clear;lia).
 exists s3. split;[|exact H3]. unfold lin3exi_bottom.leadU. fold tailGs. cbn [vobj app vtrain]. rewrite E0,vtrain_app,E1,E2. exact E3.
Qed.
(* what may stand behind the rest gap: nothing (front FV), or the saved word (front F1) *)
Definition wordOK (b:option N) : Prop := match b with
 | None => rN G=3
 | Some sv => rN G=1 /\ lin3e723_intro.priceB P sv /\ lin3e39_sz.ChSz P /\ lin3e723_intro.residueB P sv=3 end.
Definition frontE (b:option N) : front := match b with None => FV | Some _ => F1 end.
Definition growE (b:option N) : nat := match b with None => P+5 | Some _ => 3*P+9 end.
Theorem read_even mg b q s : rOK mg -> rOK (mg+1) -> wordOK b -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P -> arrives mg q s ->
 exists obj len e,StepM s obj len e /\ stateG (mg+1) (Pnx P) (frontE b,3) (q+growE b) e /\
  forall T,den (trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K None b T)) 0inf=obj (den T 0inf).
Proof.
 intros R0 R1 W Q Lim H. destruct (read_lead mg q s R0 R1 Q Lim H) as (e & O & M). destruct b as [sv|];cbn [wordOK frontE growE] in *.
 - destruct W as (Rg & Pb & Ch & Rb). rewrite Rg in M.
   pose proof (limit_mono P (2*P+1) ltac:(lia)) as L2.
   assert (WE:lin3e723_train.wideEnough P (q+P+5)) by (unfold lin3e723_train.wideEnough;lia).
   destruct (lin3e734_frozen.variable_B (mg+1) P (q+P+5) e sv ltac:(unfold rOK in R1;lia) Ch WE Pb M) as (f & X & F).
   rewrite Rb in F. do 2 eexists. exists f.
   split;[exact (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ O) (vobjXM_ok _ _ _ X))|].
   split;[unfold stateG;cbn [fst snd fK sH];replace (q+(3*P+9)) with (q+P+5+PEof P) by (unfold PEof;lia);exact F|].
   intro T. rewrite shape_even,(view_unit leadU K g _ ltac:(lia)),frozen_view. reflexivity.
 - rewrite W in M. do 2 eexists. exists e. split;[exact (fullM_motion _ _ _ _ O)|].
   split;[unfold stateG;cbn [fst snd fK sH];replace (q+(P+5)) with (q+P+5) by lia;exact M|].
   intro T. rewrite shape_even. exact (view_unit leadU K g T ltac:(lia)).
Qed.
End Read.
End lin3xt2_read.

Module lin3xv4_read.
(* The main register reads the slot that a leaned visit left, for any slot (G,a,b): bare gap G, fee a or none, word b or none. Register only: no level
   and no row.
   leadG : the six gaps P..K+1, the gap 3D+12, the train of size K+1, the rest g = G-4D-12 (D = toll - price)
   slotRead a b : what is asked of the rest, the fee and the word
   read_lean : arrival (FE,3) at size q or (FV,3) at size S q; exit (FV,3) without a word, (F1,3) with one; growth P+5, 3P+9 (word), 2P+7 (fee), 4P+11
   (fee and word); one margin level *)
Import lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e35_hcr lin3e105_skel lin3e111_marg lin3e123_tg lin3e227_upper lin3e525_tick
 lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e718_object lin3e93_sweep lin3f10_guard lin3f23_read lin3f27_link lin3h97_link
 lin3i03_meter lin3i42_link.
Local Opaque p4 BQ.
Section Read.
Variables (P K:nat) (x:Z) (G:N).
Hypothesis Big : 976<=P.
Hypothesis Lo : (3*lin3e227_upper.tollL P-3*x<=8*4^Z.of_nat P+100*Z.of_nat P)%Z.
Hypothesis Hi : (100*x<=1066*4^Z.of_nat P)%Z.
Hypothesis KP : 1<=K<P.
Hypothesis Dk : (0<=lin3e108_end.UKg K-(lin3e108_end.UKg P-x))%Z.
Local Notation D := (tollL P-x)%Z.
Local Notation t := (Z.to_N (3*D+14)).
Local Notation leadU := (lin3exi_bottom.leadU P K x).
Local Notation tailGs := (lin3xt2_read.tailGs P K x).
Local Notation g := (Z.to_N (Z.of_N G-4*D-12)).
Hypothesis Gg : (p4 (P-10)<=Z.of_N G-4*D-12<=64*p4 (Pnx P))%Z.
Lemma rest_res : rN g=rN G.
Proof.
 pose proof (lin3f27_link.p4_nonneg (P-10)) as N0.
 unfold rN. apply Nat2Z.inj. rewrite !N_nat_Z,!N2Z.inj_mod,Z2N.id by lia. change (Z.of_N 4) with 4%Z.
 replace (Z.of_N G-4*D-12)%Z with (Z.of_N G+(-D-3)*4)%Z by ring. apply Z_mod_plus_full.
Qed.
Lemma shape a b T : trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K a b T)=trailRuns leadU (runsA K (Some g) (runsA P a (runsB P b T))).
Proof. reflexivity. Qed.
Theorem read_leadG mg q s : rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P -> lin3xt2_read.arrives P mg q s ->
 exists e,vobj s (OA (leadU++dtsN K) g)=Some e /\ margin (mg+1) (p4 (Pnx P)) KV 1 (q+P+5) (rN G) e.
Proof.
 intros R0 R1 Q Lim H. set (C:=Pnx P) in *.
 destruct (lin3exi_bottom.size_facts P Big) as (w & EW & Ew & Wp & _). destruct (lin3xt2_read.tail_ok P K x Big Lo Hi KP Dk) as (Fl & Ll & Lr).
 pose proof rest_res as Rg. pose proof (lin3xt2_read.low_k P K x Big Hi KP Dk) as KL.
 assert (Gv:Z.of_N g=(Z.of_N G-4*D-12)%Z) by (pose proof (lin3f27_link.p4_nonneg (P-10));rewrite Z2N.id;lia).
 rewrite <-Gv in Gg. rewrite <-Ew in Fl,Gg. fold C in Gg. set (gg:=g) in *. clearbody gg. clear Gv.
 assert (R:(1<=mg+1)%Z) by (unfold rOK in R1;lia).
 assert (Q64:64<=q) by (unfold C,Pnx in Q;lia).
 assert (Mono:(p4 P<=p4 C)%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold C,Pnx;lia).
 assert (Y1:(64<=p4 C)%Z) by lia.
 assert (Cost:forall j,j<=3*P+12 -> (BQ (q+j)<=w)%Z).
 { intros j J. pose proof (lin3xe3_bottom.fine_cost P (q+j) ltac:(lia) ltac:(lia)). lia. }
 pose proof (limit_mono P C ltac:(unfold C,Pnx;lia)) as LC.
 pose proof (lin3exi_bottom.six_rng P P Big ltac:(lia) (le_n _)) as S1. rewrite <-Ew in S1.
 pose proof (Cost 0 ltac:(lia)) as C0. rewrite Nat.add_0_r in C0. pose proof (Cost 1 ltac:(lia)) as C1. rewrite Nat.add_1_r in C1.
 assert (Mk:exists a,vmk s (sixGap P)=Some a /\ margin (mg+1) (p4 C) KE 1 (S q) 2 a).
 { destruct H as [H|H];unfold stateG in H;cbn [fst snd fK sH] in H.
   - pose proof (lift_any mg (p4 P) C KE 1 q 3 s R0 (p4_nonneg P) ltac:(unfold C,Pnx in Q|-*;lia) H) as H1.
     destruct (lin3xe3_bottom.mark_any (mg+1) (p4 C) 1 q 3 s (sixGap P) R H1 ltac:(clear - Big C C0 EW KP Mono Wp;lia) Y1 Q64 ltac:(clear - C0 KP S1;lia) ltac:(clear - C KP Mono S1;lia)) as (a & E & V).
     unfold sixGap in V. rewrite lin3e111_int.six_res in V. exists a. exact (conj E V).
   - pose proof (lift_any mg (p4 P) C KV 1 (S q) 3 s R0 (p4_nonneg P) ltac:(unfold C,Pnx in Q|-*;(clear - Q;lia)) H) as H1.
     destruct (lin3v13_slot.rejoin_any (mg+1) (p4 C) 1 (S q) s (sixGap P) R Y1 ltac:(lia) ltac:(lia) H1 ltac:(lia) ltac:(lia)) as (a & E & V).
     unfold sixGap in V. rewrite lin3e111_int.six_res in V. exists a. exact (conj E V). }
 destruct Mk as (a & E0 & H0).
 destruct (lin3exi_bottom.marks (mg+1) (p4 C) 1 w tailGs R Y1 ltac:(clear - Big C EW KP Mono Wp;lia)
   ltac:(eapply Forall_impl;[|exact Fl];cbv beta;intros;(clear - C H1 KP Mono;lia)) (S q) 2 a ltac:(clear - Q64;lia) ltac:(intros j J;replace (S q+j) with (q+S j) by (clear;lia);apply Cost;(clear - Big J KL KP Ll;lia)) H0) as (s1 & E1 & H1).
 rewrite Ll,Lr in H1.
 destruct (scale_six (mg+1) C KE 1 K R ltac:(unfold C,Pnx;(clear - Big KP;lia)) ltac:(discriminate) ltac:(unfold C,Pnx;(clear - Big KP;lia)) (S q+(P-K+1)) s1 ltac:(clear - KP Q64;lia) ltac:(clear - Big C KP LC Lim;lia) H1) as (s2 & E2 & H2).
 replace (S q+(P-K+1)+K) with (q+(P+2)) in H2 by lia. pose proof (Cost (P+2) ltac:(lia)) as C2.
 destruct (bank_end (mg+1) (p4 C) KE 1 (q+(P+2)) s2 gg KV 1 (3+(q+(P+2))) R ltac:(clear - Big C C2 EW KP Mono Wp;lia) Y1 ltac:(clear - Big KP Q64;lia) ltac:(discriminate) H2 ltac:(clear - C C2 Gg KP;lia) ltac:(clear - C Gg;lia) eq_refl) as (s3 & E3 & H3).
 rewrite Rg in H3. replace (3+(q+(P+2))) with (q+P+5) in H3 by lia.
 exists s3. split;[|exact H3]. unfold lin3exi_bottom.leadU. fold tailGs. change (lin3e108_l1.leanGs K (P-K-1) t) with tailGs. cbn [vobj app vtrain]. rewrite E0,vtrain_app,E1,E2. exact E3.
Qed.
(* The fee behind the rest: a second unit of size P. *)
Theorem read_fee mg y q s : rOK (mg+1) -> (p4 P<=Z.of_N y<=64*p4 (Pnx P))%Z -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P ->
 margin (mg+1) (p4 (Pnx P)) KV 1 (q+P+5) 2 s ->
 exists e,vobj s (OA ([]++dtsN P) y)=Some e /\ margin (mg+1) (p4 (Pnx P)) KV 1 (q+2*P+7) (rN y) e.
Proof.
 intros R1 [Ya Yb] Q Lim H3. set (C:=Pnx P) in *.
 destruct (lin3exi_bottom.size_facts P Big) as (w & EW & Ew & Wp & _).
 assert (R:(1<=mg+1)%Z) by (unfold rOK in R1;lia).
 assert (Mono:(p4 P<=p4 C)%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold C,Pnx;lia).
 assert (Y1:(64<=p4 C)%Z) by lia.
 assert (Cost:forall j,j<=3*P+12 -> (BQ (q+j)<=w)%Z).
 { intros j J. pose proof (lin3xe3_bottom.fine_cost P (q+j) ltac:(lia) ltac:(lia)). lia. }
 pose proof (limit_mono P C ltac:(unfold C,Pnx;lia)) as LC.
 pose proof (lin3exi_bottom.six_rng P (P-1) Big ltac:(lia) ltac:(lia)) as S1. rewrite <-Ew in S1.
 pose proof (Cost (P+5) ltac:(lia)) as C3. replace (q+P+5) with (q+(P+5)) in H3 by lia.
 destruct (lin3xe3_bottom.rejoin_two (mg+1) (p4 C) 1 (q+(P+5)) s (sixGap (P-1)) R Y1 ltac:(clear - Big C C3 EW Mono Wp;lia) ltac:(clear - Big C Q;lia) H3 ltac:(clear - C3 S1;lia) ltac:(clear - Big C EW Mono S1 Wp;lia)) as (s4 & E4 & H4).
 unfold sixGap in H4. rewrite lin3e111_int.six_res in H4.
 destruct (scale_six (mg+1) C KE 1 (P-1) R ltac:(unfold C,Pnx;(clear - Big;lia)) ltac:(discriminate) ltac:(unfold C,Pnx;(clear - Big;lia)) (q+(P+5)) s4 ltac:(unfold C,Pnx in Q|-*;(clear - Big Q;lia)) ltac:(clear - Big C LC Lim;lia) H4) as (s5 & E5 & H5).
 replace (q+(P+5)+(P-1)) with (q+(2*P+4)) in H5 by lia. pose proof (Cost (2*P+4) ltac:(lia)) as C5.
 destruct (bank_end (mg+1) (p4 C) KE 1 (q+(2*P+4)) s5 y KV 1 (3+(q+(2*P+4))) R ltac:(lia) Y1 ltac:(lia) ltac:(discriminate) H5 ltac:(lia) ltac:(lia) eq_refl) as (s6 & E6 & H6).
 replace (3+(q+(2*P+4))) with (q+2*P+7) in H6 by lia.
 exists s6. split;[|exact H6]. replace P with (S (P-1)) at 1 by lia. cbn [vobj app dtsN vtrain]. unfold sixGap in E4. rewrite E4,E5. exact E6.
Qed.
Definition wordAt (r:nat) (b:option N) : Prop := match b with
 | None => r=3
 | Some sv => r=1 /\ lin3e723_intro.priceB P sv /\ lin3e39_sz.ChSz P /\ lin3e723_intro.residueB P sv=3 end.
Definition slotRead (a b:option N) : Prop := match a with
 | None => wordAt (rN G) b
 | Some y => rN G=2 /\ (p4 P<=Z.of_N y<=64*p4 (Pnx P))%Z /\ wordAt (rN y) b end.
Definition frontL (b:option N) : front := match b with None => FV | Some _ => F1 end.
Definition growL (a b:option N) : nat := match a with None => P+5 | Some _ => 2*P+7 end+match b with None => 0 | Some _ => 2*P+4 end.
Lemma word_end mg b r q s : rOK (mg+1) -> wordAt r b -> Pnx P<=q -> q+2*P+4<=limit P -> margin (mg+1) (p4 (Pnx P)) KV 1 q r s ->
 exists obj len e,StepM s obj len e /\ stateG (mg+1) (Pnx P) (frontL b,3) (q+match b with None => 0 | Some _ => 2*P+4 end) e /\ forall T,den (runsB P b T) 0inf=obj (den T 0inf).
Proof.
 intros R1 W Lq Lim M. destruct b as [sv|];cbn [wordAt frontL] in *.
 - destruct W as (-> & Pb & Ch & Rb). pose proof (limit_mono P (2*P+1) ltac:(lia)) as L2.
   assert (WE:lin3e723_train.wideEnough P q) by (unfold lin3e723_train.wideEnough,Pnx in *;lia).
   destruct (lin3e734_frozen.variable_B (mg+1) P q s sv ltac:(unfold rOK in R1;lia) Ch WE Pb M) as (f & X & F).
   rewrite Rb in F. do 2 eexists. exists f. split;[exact (vobjXM_ok _ _ _ X)|]. split;[exact F|]. intro T. rewrite frozen_view. reflexivity.
 - subst r. do 2 eexists. exists s. split;[exact (trainM_ok [] s s eq_refl)|]. split;[rewrite Nat.add_0_r;exact M|reflexivity].
Qed.
Theorem read_lean mg a b q s : rOK mg -> rOK (mg+1) -> slotRead a b -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+12<=limit P -> lin3xt2_read.arrives P mg q s ->
 exists obj len e,StepM s obj len e /\ stateG (mg+1) (Pnx P) (frontL b,3) (q+growL a b) e /\
  forall T,den (trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K a b T)) 0inf=obj (den T 0inf).
Proof.
 intros R0 R1 W Q Lim H. destruct (read_leadG mg q s R0 R1 Q ltac:(lia) H) as (e & O & M).
 destruct a as [y|];cbn [slotRead growL] in *.
 - destruct W as (Rg & Yr & Wb). rewrite Rg in M.
   destruct (read_fee mg y q e R1 Yr Q ltac:(lia) M) as (f & O2 & M2).
   destruct (word_end mg b (rN y) (q+2*P+7) f R1 Wb ltac:(lia) ltac:(lia) M2) as (o3 & l3 & e3 & Run & At & Dn).
   do 2 eexists. exists e3. split;[exact (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ O) (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ O2) Run))|].
   split;[unfold growL;replace (q+(2*P+7+match b with None => 0 | Some _ => 2*P+4 end)) with (q+2*P+7+match b with None => 0 | Some _ => 2*P+4 end) by lia;exact At|].
   intro T. rewrite shape,(view_unit leadU K g _ ltac:(lia)).
   change (runsA P (Some y) (runsB P b T)) with (trailRuns [] (runsA P (Some y) (runsB P b T))).
   rewrite (view_unit [] P y _ ltac:(lia)),Dn. reflexivity.
 - destruct (word_end mg b (rN G) (q+P+5) e R1 W ltac:(lia) ltac:(lia) M) as (o3 & l3 & e3 & Run & At & Dn).
   do 2 eexists. exists e3. split;[exact (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ O) Run)|].
   split;[unfold growL;replace (q+(P+5+match b with None => 0 | Some _ => 2*P+4 end)) with (q+P+5+match b with None => 0 | Some _ => 2*P+4 end) by lia;exact At|].
   intro T. rewrite shape,(view_unit leadU K g _ ltac:(lia)). cbn [runsA]. rewrite Dn. reflexivity.
Qed.
End Read.
End lin3xv4_read.

Module lin3xy0_read.
(* One extra visit of a row whose marker 0 is gone.
   gone_scan : a row whose last date is raised from m to S m, with nothing saved at m (lin3exv_edge.spentMark): one turn that saves nothing, then the old turns (lin3v13_scan.guardsV); arrival at the slot on KE, or on KV one further.
               First date u and marker count h are free: h = u/2 for a paid row, u = S x and h = x/2 for a row that leans at x.
   Register only (StepM): no level, no row index, no slot. *)
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e573_order lin3e659_bound lin3e227_upper lin3e714_train lin3e716_iter lin3e727_six
 lin3e716_rear lin3e93_sweep lin3f27_link lin3f10_guard lin3i42_link lin3i03_meter lin3i03_scan.
Local Opaque p4 lin3e111_marg.BQ valueAt wideMarker.
Local Transparent rearAfter savedCount.
Theorem gone_scan d r u h m a mg fr q s : let P:=dP d in let c:=savedCount d r u h (S a) in
 rOK mg -> 976<=P -> lin3e725_tag.plainRow d r -> lin3h97_row.rowOK d r u -> lin3f56_lean.clearOK d r u -> lin3e716_turn.digitOK d r m ->
 u+S a=m -> lin3v13_scan.guardsV d r u h (S a) -> lin3e725_tag.pricesFit d r m c -> 1<c -> (0<=tollL P)%Z -> lin3exv_edge.spentMark d r m ->
 fr<>FV -> 64<=q -> q+S (S a)*(P+3)+h+2<=limit P -> stateG mg P (fr,3) q s ->
 exists o l e y,StepM s o l e /\ lin3xt2_read.arrives P mg y e /\ y=q+S (S a)*(P+3)+h /\ forall B,den (rearAfter d r u h (S (S a)) B) 0inf=o (den B 0inf).
Proof.
 intros P c R0 Big Pl Ok Cl Dg Em Gd Pf C1 T0 (Ov & C64 & _ & _) Nf Q Hi H.
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia). assert (W0:wideMarker d r m=0) by exact (lin3x92_cap.marker_gone d r m Ov).
 pose proof (lin3v13_scan.savedV_le _ _ _ _ _ Gd) as Sv. fold c in Sv. pose proof Ok as (_ & Lu & _ & Mid & Lean). rewrite (Nat.mul_succ_l (S a)) in Hi|-*.
 set (fb:=match fr with F1=>true | _=>false end).
 assert (M0:funding mg fb P q 3 s) by (unfold fb,stateG in *;cbn [fst snd] in H;destruct fr;[exact H|exact H|congruence]).
 destruct (lin3xf5_scan.gone_zero d r u mg fb m c q 3 s R1 ltac:(fold P;(clear - Big P;lia)) Lu Mid Lean ltac:(clear - Big Em P;lia) W0 C1 Pf Dg Q ltac:(fold P;(clear - Big Hi P Sv c;lia)) Ov
   ltac:(intro Tl;refine (lin3x92_scan.zero_fee d r u m (q+P+1) Pl Cl ltac:(clear - Big Em P;lia) ltac:(clear - Em;lia) ltac:(fold P;(clear - Big C1 Hi P Sv c;lia)) W0 Tl _);rewrite p4_eq;unfold P in *;(clear - C64 T0;lia)) M0) as (o1 & l1 & e1 & Run1 & M1 & D1).
 fold P in M1.
 destruct (lin3v13_scan.rewind_v d r u Ok mg u h (S a) R1 (le_n _) Gd false (q+P+3+c) e1 ltac:(lia) ltac:(fold P c;lia) M1) as (o2 & l2 & e2 & y & Run2 & M2 & Sz & D2).
 fold P c in Sz,M2. exists (fun B=>o1 (o2 B)),(l1+l2),e2,y. split;[exact (StepM_trans _ _ _ _ _ _ _ Run1 Run2)|]. split.
 { unfold lin3xt2_read.arrives. destruct ((match a with 0=>negb false | S _=>true end) && lin3v13_scan.tightAt d r u h)%bool;cbn [lin3v13_scan.endF] in M2;[right|left];exact M2. }
 split;[lia|]. intro B. change (rearAfter d r u h (S (S a)) B) with (putRear d r (u+S a) c (rearAfter d r u h (S a) B)). rewrite Em,D1,D2. reflexivity.
Qed.
End lin3xy0_read.
