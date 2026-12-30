(* 7 former files, each a module of its old name. *)
From L3 Require lin3w11_mass.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c7_to_e531_head d0_to_e18_cycle d18_to_d26_hand d25_to_e24_law_p1 d25_to_s5_absorb e0_to_e0_fastphi e108_to_xv8_fall
 e15_to_e17_bval e20_to_xh4_ser e221_to_e308_gate e225_to_e226_exit e237_to_xx0_contact e270_to_e615_leaf e27_to_e38_up e28_to_e28_merge e305_to_e311_small e311_to_e525_entry
 e318_to_i23_rows e33_to_e108_tow e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e38_to_e38_fin e39_to_e311_floor e39_to_w48_pow e40_to_e273_merge e415_to_e415_join
 e445_to_i49_final e450_to_xw2_fold e495_to_e498_short e53_to_e231_rear e556_to_i44_tape e573_to_e601_four e595_to_e595_mass e702_to_xd9_head
 e772_bounds_to_bounds e774_to_e775_base e774_to_xu9_res e83_to_e105_model e89_to_e701_range e9_to_e16_pi exv_to_exv_law h17_to_x17_mark h42_to_xg2_three r2_to_r6_sym
 r_to_t_count.
From L3 Require lin3i04_start lin3i20_start.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3w11_rows.
Import lin3e41_tow lin3e9_unit lin3e27_geo lin3e39_inst lin3e227_upper lin3e437_six lin3e584_row lin3e570_row
 lin3e555_order lin3e573_order lin3e38_lvl lin3e40_w4 lin3e41_fin lin3e305_room lin3e309_factors lin3e304_many lin3i23_rows
 lin3w11_mass.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation gainAt := lin3e555_order.gainAt.
Local Opaque lamT kapT.
(* At either starting mass q the same recurrence pays every marker. *)
Definition account k q j d r : Prop :=
 forall u a,(a<=u)%nat ->
 vL (lamT (S j)) (kapT k (S j)) (valueAt d r u a)=gainAt (lamT (S j)) u a*massAt k q j.
Lemma row_account k q j d r U :
 dlam d=lamT (S j) -> dkap d=kapT k (S j) ->
 lin3x17_row.rowPrefix d (massAt k q j) r U -> account k q j d r.
Proof.
 intros El Ek P u a A. pose proof (lin3ex6u_c_h50_bridge.rect_marker _ _ _ _ P u a A) as M.
 unfold lin3h32_line.massG in M. rewrite El,Ek in M. exact M.
Qed.
Lemma gain_nn l u i : 2<=l -> 0<=gainAt l u i.
Proof. intro L. unfold gainAt. apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;unfold muL;lia. Qed.
Lemma size_ge k j : (4<=k)%nat -> (976<=PL k (S (S j)))%nat.
Proof. intro K. exact (proj1 (regPL k (S (S j)) ltac:(lia))). Qed.
Lemma size_pow n : (976<=n)%nat -> 65536*(Z.of_nat n+2)<4^Z.of_nat n.
Proof.
 intro N. induction N as [|n N IH];[vm_compute;reflexivity|].
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Lemma half_le u : (u/2<=u)%nat. Proof. apply Nat.div_le_upper_bound;lia. Qed.
End lin3w11_rows.

Module lin3w13_rootg.
Import lin3e27_geo lin3e38_sz lin3e38_lvl lin3e38_k2 lin3e41_tow lin3e83_law lin3e223_place lin3e257_measured lin3e504_hist lin3e546_gate lin3e555_order
 lin3e573_order lin3e669_origin lin3e9_unit lin3e671_law lin3e548_cut lin3i04_start lin3e550_scale lin3e547_product lin3e309_factors lin3e305_room
 lin3e504_band lin3e92_inv lin3e38_fin.
Lemma reg_row k : (4<=k)%nat -> RegSz (upperP k).
Proof. intro K. exact (regPL k 1 ltac:(lia)). Qed.
Lemma yq_pos k : (4<=k)%nat -> 0<Yq k 20 5.
Proof. intro K. apply lin3e92_inv.Yq_pos;first [exact K|unfold expOK;lia|lia]. Qed.
Import lin3e227_upper.
(* Put the price ceiling, AP and the toll in one unit of account.
   The last two implications express the reserve needed at level four
   and the maximum excess allowed on a full crossing. *)
Record thresholds k : Prop := {
 limit_nn : 0<=limitMass k;
 limit_high : 4*limitMass k<=lam2*root_power k;
 ap_band : 30*limitMass k<=vL lam2 (kap2K k) (AP (upperP k))<8*lam2*root_power k;
 toll_mass : 3*vL lam2 (kap2K k) (tollL (upperP k))<32*lam2*root_power k;
 toll_room : forall x,vL lam2 (kap2K k) x<=41*limitMass k ->
    root_power k<=4*(tollL (upperP k)-x);
 fee_room : forall x,vL lam2 (kap2K k) x<=256*limitMass k ->
    x-tollL (upperP k)<=64*root_power k
}.
Lemma root_bounds k : (4<=k)%nat -> thresholds k.
Proof.
 intro K. pose proof (reg_row k K) as R.
 pose proof (proj1 (lin3e547_bounds.ceiling_bounds k K)) as N.
 pose proof (lin3h78_wide.ap_form _ R) as A. pose proof (lin3h78_wide.toll_form _ R) as T.
 pose proof (lin3e547_bounds.tiny_pad (upperP k) ltac:(unfold RegSz in R;lia)) as B.
 constructor;unfold limitMass,root_power,vL,lam2,M2K in *;fold (upperP k) in *;intros;lia.
Qed.
Theorem date_between k C : (4<=k)%nat -> rootLimit k C -> ~rootLimit k (S C) -> rootDate k=S C.
Proof.
 intros K A B. pose proof (at_cut k _ C ltac:(lia) (root_date k K)) as L. pose proof (at_cut k _ (S C) ltac:(lia) (root_date k K)) as H.
 pose proof (proj1 L A) as P. assert (J:~(S C<rootDate k)%nat) by (intro W;exact (B (proj2 H W))). lia.
Qed.
End lin3w13_rootg.

Module lin3exv_rows.
(* The next row's marker 0 is about four times the value, for every level k and row j.  Coordinates: j = row - 2 (lin3w11_rows.account), the root row is lowD k 3.
   four_exact: the exact identity on masses.  At t: the row at date 4t, marker 2t (its price at a date 0 mod 4); the root at date 4t-1, marker 2t (its extra marker (C+1)/2 at C = 3 mod 4);
   the next row at date t-3, marker 0. *)
Import lin3e27_geo lin3e38_lvl lin3e38_k2 lin3e39_inst lin3e40_w4 lin3e41_tow lin3e83_law lin3e223_place lin3e257_measured lin3e504_hist lin3e547_product
 lin3e549_second lin3e555_order lin3e573_order lin3w11_mass lin3w11_rows lin3exv_law.
Local Opaque lamT.
Lemma lam_S i : lamT (S i)=mm (lamT i)*mm (lamT i). Proof. exact (next_square (lamT i)). Qed.
Lemma size_S k i : 4^Z.of_nat (PL k (S i))=65536*(4^Z.of_nat (PL k i))^4.
Proof. exact (lin3e305_transfer.quartic_size (PL k i)). Qed.
Local Notation rootSeed b k := (@lin3h15_e504_hist.due b k 0%nat).
Lemma root_mass_at b k u i : (4<=k)%nat -> (i<=u)%nat ->
 vL (lamT 0) (kapT k 0) (valueAt (lowD k 3) (rootSeed b k) u i)=
 gainAt (lamT 0) u i*lin3h68_root.startMassL b k.
Proof.
 intros K I. pose proof (proj1 (proj1 (lin3e669_origin.bottom_ready k K))) as D.
 exact (mass_mark _ _ u i D I).
Qed.
(* Let a count plain factors in the opening payment. The root supplies
   two at visit 4t-1, an ordinary row three at visit 4t. Thus the same
   exponent identity sends both prices to marker zero above. *)
Notation rootPrice := lin3xk4_tight.rootPrice.
Theorem four_exact P l V t u a : (3<=t)%nat -> (u+3=4*t+a)%nat ->
 mm l^3*(gainAt (lamNext l) (t-3) 0*(lin3e302_pure.factor P l*(muL l*(l^Z.of_nat a*V))))=
 Sp l*Gr l (4^Z.of_nat P)*(gainAt l u (2*t)*V).
Proof.
 intros T U. unfold gainAt,mm,lamNext. rewrite Nat.sub_0_r,lin3e302_positive.factor_product.
 change (Z.of_nat 0) with 0. rewrite Z.pow_0_r,<-Z.pow_mul_r by lia.
 rewrite (Z.pow_mul_l l (muL l) (2*Z.of_nat (t-3))).
 replace (Z.of_nat (2*t)) with (2*Z.of_nat (t-3)+6) by lia.
 replace (Z.of_nat (u-2*t)) with (2*Z.of_nat (t-3)+3+Z.of_nat a) by lia.
 rewrite !Z.pow_add_r by lia. ring.
Qed.
End lin3exv_rows.

Module lin3x92_cap.
Import lin3e41_tow lin3e573_order lin3e9_unit lin3e653_find lin3e659_bound.
Local Opaque AP.
Lemma marker_gone d r u : AP (dP d)<valueAt d r u 0 -> wideMarker d r u=0%nat.
Proof.
 intro H. destruct (boundary_spec (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2)) as (_ & _ & G). fold (wideMarker d r u) in G.
 destruct (Nat.eq_dec (wideMarker d r u) 0);[assumption|].
 specialize (G 0%nat ltac:(lia)). apply Z.leb_le in G. lia.
Qed.
End lin3x92_cap.

Module lin3w23_marker.
Import lin3e659_bound lin3e699_pin lin3e27_geo lin3e83_law lin3e257_measured lin3e555_order lin3e699_guard
 lin3e699_bound lin3e573_order lin3e38_k2 lin3e223_place lin3e227_upper lin3e9_unit lin3e93_sweep
 lin3h68_root lin3e547_product lin3e309_factors lin3i04_start lin3w13_rootg.
Local Notation root b k := (@lin3h15_e504_hist.due b k 0%nat).
Local Opaque valueAt startMass base_power limitMass seedFactor N1 N2.
(* The initial scale is the only difference between the two roots. *)
Lemma root_cap b k u j m : (4<=k)%nat -> (j<=u)%nat -> 0<=m ->
 gainAt lam2 u j*Yq k 20 5*N1<=m*seedFactor b*(N2*base_power k) ->
 vL lam2 (kap2K k) (valueAt (lowD k 3) (root b k) u j)<=m*limitMass k.
Proof.
 intros K J M H. pose proof (factor_range b) as F.
 pose proof (sharp_limit k _ (m*seedFactor b) K (lin3w11_rows.gain_nn lam2 u j ltac:(unfold lam2;lia)) ltac:(nia) H) as A.
 rewrite (mass_scale b k K) in A.
 change (vL (lin3e39_inst.lamT 0) (lin3e39_inst.kapT k 0)
   (valueAt (lowD k 3) (root b k) u j)<=m*limitMass k).
 rewrite lin3exv_rows.root_mass_at by assumption.
 change (gainAt lam2 u j*startMassL b k<=m*limitMass k).
 apply (proj2 (Z.mul_le_mono_pos_l _ _ (seedFactor b) ltac:(lia))). clear - A. nia.
Qed.
(* Marker zero on visit S q has multiplier lam2^(q+1).
   Multiplying by lam2 and the opening token gives measured k q. *)
Lemma marker_mass b k q m t : (4<=k)%nat -> 0<=m ->
 N1<=m*N2*(t*lam2) -> t*measured k q<=seedFactor b*2^pK k ->
 vL lam2 (kap2K k) (valueAt (lowD k 3) (root b k) (S q) 0)<=m*limitMass k.
Proof.
 intros K M Check H. apply root_cap;[exact K|lia|exact M|].
 assert (Y:0<=gainAt lam2 (S q) 0*Yq k 20 5)
   by (apply Z.mul_nonneg_nonneg;[apply lin3w11_rows.gain_nn;unfold lam2;lia|pose proof (yq_pos k K);lia]).
 pose proof (Z.mul_le_mono_nonneg_l _ _ _ Y Check) as C.
 assert (P:0<=m*N2) by (apply Z.mul_nonneg_nonneg;[exact M|vm_compute;discriminate]).
 pose proof (Z.mul_le_mono_nonneg_l _ _ _ P H) as B. clear - B C.
 unfold gainAt,measured in *. rewrite !Nat.sub_0_r in *.
 change (muL lam2^Z.of_nat 0) with 1 in *.
 replace (Z.of_nat (q+2)) with (Z.succ (Z.of_nat (S q))) in B by lia.
 rewrite Z.pow_succ_r in B by lia. change (base_power k) with (2^pK k). nia.
Qed.
Lemma kept b k q : (4<=k)%nat -> 160*1021*256*1021*measured k q<=seedFactor b*2^pK k ->
 valueAt (lowD k 3) (root b k) (S q) 0<=AP (upperP k).
Proof.
 intros K H. pose proof (marker_mass b k q 30 (160*1021*256*1021) K ltac:(lia) ltac:(vm_compute;discriminate) H) as M.
 pose proof (proj1 (ap_band _ (root_bounds k K))) as L. unfold vL,lam2 in M,L. lia.
Qed.
Lemma fee_cap b k q : (4<=k)%nat -> 5*1021*256*1021*measured k q<=seedFactor b*2^pK k ->
 valueAt (lowD k 3) (root b k) (S q) 0-tollL (upperP k)<=64*p4 (upperP k).
Proof.
 intros K H. pose proof (marker_mass b k q 256 (5*1021*256*1021) K ltac:(lia) ltac:(vm_compute;discriminate) H) as M.
 rewrite p4_eq. exact (fee_room k (root_bounds k K) _ M).
Qed.
Local Transparent seedFactor pK.
Import lin3e504_hist.
Theorem last_marker k : (6<=k)%nat -> (0<wideMarker (lowD k 3) (due k 0%nat) (lastTurn k))%nat.
Proof.
 intros K. destruct (turn_spec k K) as (T & _ & All).
 destruct (lastTurn k) as [|p] eqn:E;[exfalso;lia|].
 pose proof (All p (Nat.lt_succ_diag_r p)) as A. unfold turnsOK in A. apply Z.ltb_lt in A. rewrite lin3w02_s16gen.charge_measured in A.
 apply lin3f68_mark.marker_pos;[apply Nat.div_str_pos;lia|].
 apply (kept false k p ltac:(lia)).
 change (seedFactor false) with 1. lia.
Qed.
End lin3w23_marker.

Module lin3xu2_enter.
(* how a climber with price x > AP P comes to `highSlot`: it drops the marker of the last saved gap, the fresh register of size P stands
   in front of the slot marker with x cells left, drops the six-gap marker 6 LpN P + 2, and crosses the slot marker with size P - 1. The landing premise is LandG at size K = P - 1. Any residue class cl, no route.
   Also: `windowed` from a residue (root scale and row-three scale). *)
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s3_ret lin3d25_train lin3s7_blk lin3e9_unit lin3e9_inv lin3e15_ucls lin3e17_law
 lin3e17_val lin3e24_end lin3e24_law lin3e108_end lin3e28_merge lin3e35_kap lin3e35_cst lin3e35_size lin3e38_sz lin3e38_lvl lin3e38_k2 lin3e772_index
 lin3e774_residue lin3e774_clock lin3e525_tick lin3e775_drop lin3e775_base lin3e775_seed lin3xu2_seed lin3xu2_core.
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
 pose proof (KR_UKg K ltac:(lia)) as KK. pose proof (KR_KU K ltac:((clear - Big K; lia))) as KU0. pose proof (KR_R P Rg) as KP.
 pose proof (LpN_Z P) as LP. fold (scale (S P)) in LP. rewrite scaleS in LP. pose proof (LpN_S K) as LS. rewrite <-EP in LS.
 pose proof (kapG_le 3 K) as K3. pose proof (LpN_lin P) as Lin.
 assert (Six:Z.of_N (sixGap P)=6*Z.of_N (LpN P)) by (unfold sixGap;rewrite lin3e0_fastphi.LpF_eq;lia).
 set (G1:=(G-bOf (S P) s)%N). assert (EG:Z.of_N G1=x) by (unfold G1;(clear - Am Big Ex K LP LS Lin R0 Six UC UK0; lia)).
 destruct (fresh_gap K G1 (UKg P-x) ltac:(lia) ltac:(rewrite <-EP;lia) ltac:(lia)) as [Hb Er]. rewrite <-EP in Hb,Er.
 replace (UKg K-UKg P+x) with (Z.of_N (G1-bOf P (freshN P))) in Land by lia. rewrite N2Z.id in Land.
 destruct Land as (u & hb & HL).
 assert (Unit:let s':=exSG cl K u hb in let n':=exNG cl K u hb in forall l rr,(s'<=2*LpN (S K))%N /\ (65<=n')%N /\
   3*Z.of_N s'+Z.of_N n'+3*(UKg K-(UKg P-x))=KU K /\ Z.of_N (bOf (S K) s')+Z.of_N (ue cl)-4=KR K-4*(UKg K-(UKg P-x)) /\
   cfgR l 2 (enc (phiO P (N.to_nat (freshN P)))) (tc t1 *> [S0]^^(N.to_nat G1) *> [S1]^^6 *> [S0]^^(N.to_nat (sixGap P)) *> rr) -[tm]->*
   cfgR (ls l [2;N.to_nat (N.of_nat (6*Lp P+2))]%nat) (N.to_nat n') (enc (phiO P (N.to_nat s'))) (tc t1 *> [S0]^^(N.to_nat (sixGap P-ue cl)) *> rr)).
 { intros s' n' l rr. pose proof (eG_unit_w cl Ok Run K ltac:((clear - Am Big EG Er G1 Hb K K3 LS Lin Six UC UK0; lia)) (freshN P) 2 G1 (sixGap P) l rr u hb) as Go.
   rewrite <-EP in Go. specialize (Go (fresh_le P) Hb HL Am). cbv zeta in Go. rewrite Er in Go. rewrite <-EP.
   destruct Go as (A1 & A2 & A3 & A4 & Go). split;[exact A1|]. split;[exact A2|]. split;[exact A3|]. split;[exact A4|].
   replace (N.to_nat (N.of_nat (6*Lp P+2))) with (6+3*N.to_nat (freshN P)+N.to_nat 2)%nat by (pose proof (fresh_block P);lia). exact Go. }
 cbv zeta in Unit.
 destruct (Unit 0inf 0inf) as (A1 & A2 & A3 & A4 & _).
 set (a:=exSG cl K u hb) in *. set (b:=exNG cl K u hb) in *.
 assert (EA:lowAim K a (sixGap P-ue cl)=lowStart P x+2*scale (S P)).
 { unfold lowAim,lowStart,chargeAt. rewrite (low_correction K ltac:((clear - Am Big EG Er G1 Hb K K3 LS Lin Six UC UK0; lia))),(scaleS P). (clear - A4 Big EG Er G1 K KK LP LS Lin Six Small UC UK0 a; lia). }
 assert (EB:label a b=KR P-3*x+6) by (unfold label;(clear - A3 Am Big EG Er G1 Hb K K3 KK KP KU0 LP LS Lin Six UC UK0 a b; lia)).
 exists a,b. split.
 - unfold highSlot. fold K. split;[(clear - A4 Am Big EG Er G1 Hb K K3 KK LS Lin Six Small UC UK0 a; lia)|]. split;[rewrite EP;exact A1|]. split;[unfold lowStart,chargeAt;rewrite (scaleS P);(clear - Big EG Er G1 K LP LS Lin UC UK0; lia)|exact (conj EA EB)].
 - intros l rr.
   pose proof (flevel_bOf (S P) s G ltac:(lia) ltac:((clear - Am Big EG Er G1 Hb K K3 LS Lin Six UC UK0; lia))) as Ef.
   destruct (lin3s3_fdesc.flevel_spec (S P) t1 s G _ l (N.to_nat n) ([S1]^^6 *> [S0]^^(N.to_nat (sixGap P)) *> trainR (map N.to_nat (dtsN P)) rr)
      (or_intror eq_refl) ltac:((clear - Big; lia)) Hs Ef) as (_ & R1).
   eapply evstep_trans;[exact R1|]. replace (S P-1)%nat with P by (clear - Am Big EG Er G1 Hb K K3 LP LS Lin Six UC UK0; lia). fold G1.
   destruct (Unit (ls l [2;6+3*N.to_nat s+N.to_nat n]%nat) (trainR (map N.to_nat (dtsN P)) rr)) as (_ & _ & _ & _ & Go).
   unfold pos. rewrite <-EP. change (btoks [N.of_nat (6*Lp P+2);(6+3*s+n)%N]) with ([2;N.to_nat (N.of_nat (6*Lp P+2))]++btoks [(6+3*s+n)%N])%nat.
   rewrite ls_app3. cbn [btoks flat_map app]. replace (N.to_nat (6+3*s+n)) with (6+3*N.to_nat s+N.to_nat n)%nat by lia.
   replace (N.to_nat (freshN P)) with (2*Lp P-2)%nat in Go by (pose proof (fresh_block P);(clear - Am Big EG Er G1 H Hb K K3 LS Lin Six UC UK0; lia)).
   exact Go.
Qed.
End lin3xu2_enter.

Module lin3xu2_row.
(* The cascade as a visit of a row.  Any frame d, any row (rs any list, so any row index), no route, no level; the residue only through `windowed`.
   cascade_row  strip j, contact inside the slot marker (lin3xd0_row.shortScan);  high_row  strip S i, price past the slot marker (last landing at size P - 1, as in the lean law);
   lean_row     15A > 512 X: the register falls as a whole train of size q (the lean law's tape at i = 0). *)
(* the markers a visit leaves, first dropped first, then its token *)
Import lin3e15_ucls lin3e15_cross lin3e41_tow lin3e276_trail lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3d25_train lin3d28_dd
 lin3s3_ret lin3m2_ahalf lin3e8_arith lin3e9_ret lin3e9_unit lin3e9_inv lin3e11_inv lin3e17_val lin3e17_ret lin3e20_asc lin3e20_zone lin3e34_tr lin3e525_tick
 lin3e525_pass lin3e40_cross lin3e38_sz lin3e223_place lin3e280_gap lin3e672_lean lin3e774_residue lin3e103_asc lin3e108_end lin3e772_index lin3e775_base
 lin3e775_bill lin3e775_walk lin3xu2_seed lin3xu2_fall lin3xu2_core lin3xu2_enter.
Definition dropped (ms:list Z) (tok:Z) := map (fun m=>Z.to_N (m-2)) ms++[Z.to_N (tok-2)].
Definition shortTape g R q n T := sRuns (WOv (q+n+3))++(S0,Z.to_N (Z.of_N g-4-shortCost q n T))::R.
Definition cascadeBack P j x g R := let '(ws,(q,n,T,v)):=cascade P j x in trailRuns (dropped (ws++[v]) (shortToken n T)) (shortTape g R q n T).
Definition highBack P i x g R := let '(ws,(q,n,T,v)):=cascadeH P i x in trailRuns (dropped ((sixLabel P::ws)++[v]) (shortToken n T)) (shortTape g R q n T).
Definition leanBack P i x g R := let '(ws,(q,n,T,v)):=cascadeH P i x in trailRuns (dropped ((sixLabel P::ws)++[v]) (Z.of_nat (6*Lp q+2))) (placeTape q n T g R).

Lemma gaps_many ms : forall m t,
 gapsR (rev (map Z.to_N (m::ms))) t=[S0]^^(N.to_nat (Z.to_N m-2)) *> trailR (map (fun m=>Z.to_N (m-2)) ms) ([S1]^^6 *> t).
Proof.
 intros m t. cbn [map]. rewrite gapsR_trail,map_map. do 2 f_equal. apply map_ext. intro z. lia.
Qed.
Lemma lift P r rs X Y s n g R Bs seen ws v tok W :
 RegSz P -> Z.of_N (6+3*s+n)=X -> left_labels P rs r s n Bs -> ge2 Bs ->
 Forall (fun m=>6<=m) (seen++ws) -> 6<=v -> 2<=tok ->
 (forall l,ge2 (leftOf ws++leftOf seen++Bs) ->
   lin3e230_enter.upAt P l s n Y (trailR (gapsOf P rs++[sixGap P]) (trainR (map N.to_nat (dtsN P)) (Dd *> [S0]^^(N.to_nat g) *> den R 0inf))) -[tm]->+
   Walk l (Z.to_N v::leftOf ws++leftOf seen++Bs) (Z.to_N tok) W) ->
 AscWR P s n Y [(gapsOf P rs++[sixGap P],Some g,None)] R (Z.to_N X) [(gapsOf P (removelast (newL P r rs)),None,None)] (trailRuns (dropped ((seen++ws)++[v]) tok) W).
Proof.
 intros [HP _] EX Lab HB All V6 Tok Run l.
 assert (Side:leftOf ws++leftOf seen++Bs=rev (map Z.to_N (seen++ws))++Bs)
   by (unfold leftOf;rewrite map_app,rev_app_distr,app_assoc;reflexivity).
 rewrite Side in Run.
 assert (Good:ge2 (rev (map Z.to_N (seen++ws))++Bs)).
 { apply Forall_app. split;[|exact HB]. apply Forall_rev,Forall_map. revert All. apply Forall_impl. intros z Hz. lia. }
 exists (Z.to_N v::rev (map Z.to_N (seen++ws))++Bs),(Z.to_N tok),W. split.
 - unfold Arr. rewrite denZ_cons,denA_some by lia. exact (Run l Good).
 - split;[constructor;[lia|exact Good]|]. split;[lia|].
   replace (Z.to_N v::rev (map Z.to_N (seen++ws))++Bs) with (rev (map Z.to_N ((seen++ws)++[v]))++Bs)
     by (rewrite map_app,rev_app_distr;reflexivity).
   destruct ((seen++ws)++[v]) as [|m ms] eqn:Ems;[destruct (seen++ws);discriminate|].
   rewrite gapsR_app,gaps_many.
   assert (EX0:Z.to_N X=bigToken s n) by (unfold bigToken;lia). rewrite EX0.
   pose proof (restore_row P r rs s n Bs (Z.to_N m) (trailRuns (map (fun m=>Z.to_N (m-2)) ms++[Z.to_N (tok-2)]) W) Lab) as RR.
   rewrite trailRuns_den,trailR_app,trailR_one in RR. replace (Z.to_N (tok-2)) with (Z.to_N tok-2)%N in RR by lia.
   refine (eq_trans RR _). unfold restored,dropped. cbn [map app].
   rewrite !denZ_cons. cbn [runsZ runsA runsB]. rewrite !trailRuns_den,!trailR_app,?trailR_one.
   replace (Z.to_N m-2)%N with (Z.to_N (m-2)) by lia.
   replace (Z.to_N tok-2)%N with (Z.to_N (tok-2)) by lia. cbn [trailR].
   rewrite ?trailR_app. cbn [trailR]. reflexivity.
Qed.
(* At either entrance, the markers already on the tape join the
   markers still to be crossed. Only the latter cost a walk. *)
Lemma finish_strip {P r rs X Y s n g R Bs h x j seen start ws q u T v} :
 RegSz P -> Z.of_N (6+3*s+n)=X -> left_labels P rs r s n Bs -> ge2 Bs ->
 (2<=h)%nat -> (h+j<P)%nat -> windowed P h x -> onStrip P j x ->
 lin3e776_enough.enoughSlot P g -> lin3xu9_cast.arrival P h x j seen start ws q u T v ->
 (forall l t,lin3e230_enter.upAt P l s n Y (trailR (gapsOf P rs++[sixGap P]) (trainR (map N.to_nat (dtsN P)) t)) -[tm]->*
   start (ls l (btoks (leftOf seen++Bs))) t) ->
 AscWR P s n Y [(gapsOf P rs++[sixGap P],Some g,None)] R (Z.to_N X) [(gapsOf P (removelast (newL P r rs)),None,None)]
   (trailRuns (dropped ((seen++ws)++[v]) (shortToken u T)) (shortTape g R q u T)).
Proof.
 intros Reg E Lab Ge H2 Lg W On Fee A Cross.
 destruct (lin3xu9_cast.child_after H2 Lg (lin3xu9_cast.fam_windowed _ _ _ W) (proj2 On) A) as (i & m & Bill & Run).
 destruct A as [(_ & All & V6 & _ & Sum & _) _].
 pose proof (short_cost P q u T i m ltac:(lia) Bill) as Small.
 unfold lin3e776_enough.enoughSlot in Fee. pose proof (scale_pos P) as X0.
 assert (Hg:(4100<=g)%N) by (clear - Fee X0;nia).
 assert (Room:shortCost q u T<=Z.of_N g-4) by (clear - Small Fee;lia).
 apply (lift P r rs X Y s n g R Bs seen ws v (shortToken u T) _ Reg E Lab Ge All V6).
 - pose proof (proj1 (short_walk q u T v i m g Bs 0inf R Bill Hg V6 Room)). lia.
 - intros l _. eapply evstep_progress_trans;[apply Cross|].
   pose proof (Run g (ls l (btoks (leftOf seen++Bs))) (den R 0inf) Hg) as Go.
   rewrite <-ls_app3,<-btoks_app in Go.
   exact (progress_trans _ _ _ _ Go (proj2 (short_walk q u T v i m g _ l R Bill Hg V6 Room))).
Qed.

Theorem cascade_row d r rs g R j :
 let P:=dP d in let x:=lastPaid P r rs in
 lin3xd0_row.shortScan d r rs -> (2<=dh d)%nat -> (dh d+j<P)%nat -> windowed P (dh d) x -> onStrip P j x -> lin3e776_enough.enoughSlot P g ->
 walks P r [(gapsOf P rs++[sixGap P],Some g,None)] R [(gapsOf P (removelast (newL P r rs)),None,None)] (cascadeBack P j x g R).
Proof.
 intros P x Scan H2 Lg W On Fee X Y s n Sn E B. pose proof Scan as (_ & Reg & _). fold P in Reg.
 destruct (lin3xd0_row.cross_short d r rs s n Y Scan Sn ltac:(fold P;lia)) as (Bs & a & b & Cr & E0 & CD & Labels).
 fold P in Cr,CD,Labels. fold x in CD. destruct Cr as (Ge & _ & Cross).
 pose proof (lin3xu9_cast.visitBG P (dh d) x a b (ue (dcl d)) j Reg H2 Lg (lin3xu9_cast.fam_windowed _ _ _ W) (conj E0 CD) On) as V. unfold cascadeBack.
 destruct (cascade P j x) as [ws [[[q u] T] v]]. destruct V as [A _].
 refine (finish_strip (Y:=Y) (R:=R) Reg E Labels Ge H2 Lg W On Fee A _).
 intros l t. exact (Cross l _).
Qed.

(* a paid contact v at size P: it lands and the marker behind it is long.  Asked of every contact but the last: the last, x, is past the last landing of size P
   (x > AP P), so asking it there would make the premise empty; it lands at size P - 1 instead. *)
Definition paidAt d v := let P:=dP d in dlo d<=v<=AP P /\ LandG (dcl d) P (Z.to_N v).
Definition highScan d r rs := let P:=dP d in let x:=lastPaid P r rs in
 LvD d /\ RegSz P /\ (forall v,dlo d<=v<=AP P -> 4100<=KR P+4-3*v) /\
 Forall (fun v=>dlo d<=v<=AP P) rs /\ Forall (paidAt d) (removelast (newL P r rs)) /\
 0<=x /\ 0<=UKg (P-1)-UKg P+x /\ LandG (dcl d) (P-1) (Z.to_N (UKg (P-1)-UKg P+x)).
Lemma cross_front d r rs : let P:=dP d in
 LvD d -> (forall v,dlo d<=v<=AP P -> 4100<=KR P+4-3*v) -> Forall (fun v=>dlo d<=v<=AP P) rs -> Forall (paidAt d) (removelast (newL P r rs)) ->
 CrossG (dcl d) P r (gapsOf P rs) /\ trR (KR P) r (map gz (gapsOf P rs))=newL P r rs.
Proof.
 intros P D Gap Rs Paid. pose proof D as (_ & _ & _ & LO & _).
 assert (V:Forall (fun x=>4100<=KR P+4-3*x) rs) by (eapply Forall_impl;[exact Gap|exact Rs]).
 destruct (gap_data P rs V) as [E Big]. rewrite E.
 split;[split;[exact Big|]|reflexivity]. rewrite E.
 eapply Forall_impl;[|exact Paid]. intros x [Bd Ld]. split;[lia|exact Ld].
Qed.
Lemma enter_row d r rs s n Y :
 let P:=dP d in let x:=lastPaid P r rs in
 highScan d r rs -> (s<=2*LpN (S P))%N -> Z.of_N Y-Z.of_N (bOf (S P) s)=r ->
 exists Bs a b G,ge2 Bs /\ left_labels P rs r s n Bs /\ highSlot P x a b G /\
 forall l t,lin3e230_enter.upAt P l s n Y (trailR (gapsOf P rs++[sixGap P]) (trainR (map N.to_nat (dtsN P)) t)) -[tm]->*
  pos (P-1) a b G P (ls l (btoks (leftOf [sixLabel P]++Bs))) t.
Proof.
 intros P x (D & Reg & Gap & Rs & Paid & X0 & R0 & Land) S0 Er. fold P in Reg,Gap,Rs,Paid. fold P in X0,R0,Land. fold x in X0,R0,Land.
 pose proof D as (HP & _ & (Ok & Run & Bound) & LO & _).
 fold P in HP.
 destruct (cross_front d r rs D Gap Rs Paid) as [V Q]. fold P in V,Q.
 assert (Xl:rAt (KR P) r (map gz (gapsOf P rs))=x) by (rewrite <-trR_last,Q;reflexivity).
 rewrite <-Er in V.
 destruct (crossU_run (dcl d) P Ok Run ltac:(lia) ltac:(lia) (gapsOf P rs) s n Y S0 V) as (Bs & s1 & n1 & (Ge & Hs1 & Cross) & Last & Lab).
 rewrite Er in Last,Lab. rewrite Xl in Last. rewrite Q in Lab.
 destruct (enter_high (dcl d) P s1 n1 (geOf (dcl d) Y (gapsOf P rs)) x Reg Ok Run ltac:(lia) Hs1 Last X0 R0 Land) as (a & b & Slot & Go).
 exists ((6+3*s1+n1)%N::Bs),a,b,(sixGap P-ue (dcl d))%N. split;[constructor;[lia|exact Ge]|]. split.
 - unfold left_labels. cbn [rev]. rewrite map_app. cbn [map]. rewrite Lab. f_equal. rewrite (KR_KU P ltac:(lia)). reflexivity.
 - split;[exact Slot|]. intros l t. rewrite trailR_app,trailR_one. unfold lin3e230_enter.upAt.
   eapply evstep_trans;[apply Cross|].
   replace (leftOf [sixLabel P]) with [N.of_nat (6*Lp P+2)] by
     (unfold leftOf,sixLabel;rewrite LpN_eq;cbn [app map rev];f_equal;lia).
   change (N.of_nat (6*Lp P+2)::(6+3*s1+n1)%N::Bs) with ([N.of_nat (6*Lp P+2);(6+3*s1+n1)%N]++Bs). rewrite btoks_app,ls_app3. apply Go.
Qed.
Theorem high_row d r rs g R i :
 let P:=dP d in let x:=lastPaid P r rs in
 highScan d r rs -> (2<=dh d)%nat -> (dh d+S i<P)%nat -> windowed P (dh d) x -> onStrip P (S i) x -> lin3e776_enough.enoughSlot P g ->
 walks P r [(gapsOf P rs++[sixGap P],Some g,None)] R [(gapsOf P (removelast (newL P r rs)),None,None)] (highBack P i x g R).
Proof.
 intros P x Scan H2 Lg W On Fee X Y s n Sn E B. pose proof Scan as (_ & Reg & _). fold P in Reg.
 destruct (enter_row d r rs s n Y Scan Sn ltac:(fold P;lia)) as (Bs & a & b & G & Ge & Labels & Slot & Cross).
 fold P in Labels,Slot,Cross. fold x in Slot.
 pose proof (lin3xu9_cast.visitHG P (dh d) x a b G i H2 Lg (lin3xu9_cast.fam_windowed _ _ _ W) Slot (proj1 On)) as V. unfold highBack.
 destruct (cascadeH P i x) as [ws [[[q u] T] v]]. destruct V as [A _].
 refine (finish_strip (Y:=Y) (R:=R) Reg E Labels Ge H2 Lg W On Fee A _).
 intros l t. exact (Cross l _).
Qed.
Theorem lean_row d r rs g R i :
 let P:=dP d in let x:=lastPaid P r rs in
 highScan d r rs -> (2<=dh d)%nat -> (dh d+S i<P)%nat -> windowed P (dh d) x -> 512*scale P<15*chargeAt P x ->
 (let '(_,(q,_,T,_)):=cascadeH P i x in fellAll q T) ->
 walks P r [(gapsOf P rs++[sixGap P],Some g,None)] R [(gapsOf P (removelast (newL P r rs)),None,None)] (leanBack P i x g R).
Proof.
 intros P x Scan H2 Lg W Hi Fell X Y s n Sn E B. pose proof Scan as (_ & Reg & _). fold P in Reg.
 destruct (enter_row d r rs s n Y Scan Sn ltac:(fold P;lia)) as (Bs & a & b & G & Ge & Labels & Slot & Cross).
 fold P in Labels,Slot,Cross. fold x in Slot.
 pose proof (lin3xu9_cast.beyond_strip P (S i) x ltac:(lia) Hi) as Top.
 pose proof (lin3xu9_cast.visitHG P (dh d) x a b G i H2 Lg (lin3xu9_cast.fam_windowed _ _ _ W) Slot Top) as V.
 unfold leanBack. destruct (cascadeH P i x) as [ws [[[q u] T] v]].
 destruct V as [((Len & All & V6 & Hn & Sum & N0 & _) & _ & _ & Run) _].
 apply (lift P r rs X Y s n g R Bs [sixLabel P] ws v (Z.of_nat (6*Lp q+2)) _ Reg E Labels Ge All V6 ltac:(lia)).
 intros l Good.
 eapply evstep_progress_trans;[apply Cross|].
 eapply evstep_progress_trans;[apply Run|]. rewrite <-ls_app3,<-btoks_app.
 replace (Z.to_N (Z.of_nat (6*Lp q+2))) with (N.of_nat (6*Lp q+2)) by lia.
 exact (place_end P q u T v l _ g R ltac:(lia) ltac:(lia) N0 Fell V6 Good).
Qed.
End lin3xu2_row.
