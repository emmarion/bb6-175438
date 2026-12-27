(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_e25_far2 e101_to_e121_lev e105_to_e707_train e110_to_h08_path e111_to_e612_bound e17_to_f74_low e184_to_e227_upper
 e20_to_ex5_tie e232_to_e493_land e259_to_i38_budget e309_factors_to_numbers e30_to_e40_chk e313_to_e593_input e318_to_e675_turn e33_to_e115_p10
 e343_to_e695_law e38_to_e579_speed e445_to_i49_final e448_to_f23_slots e450_to_xi2_site e477_to_f03_head e491_to_e706_join e499_to_e512_hit
 e516_to_e715_compare e650_to_xv4_visit e674_to_i47_put e708_to_x04_series e714_to_x04_gap e715_to_v19_ctwo e74_to_e196_spill e774_to_xf2_cut
 e83_to_e89_tokj e84_to_e714_step f02_to_zq_fold f11_to_f80_f12_child f14_to_v07_marg f17_to_h93_rows i04_to_w08_occ v19_to_w37_seed w12_to_w14_rootg
 w14_to_x04_exits w22_to_xh1_guard x04_to_zg_exit.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3w14_stop.
Import lin3e257_measured lin3e259_index lin3e221_loop lin3b2_rle lin3e671_law lin3e37_lean lin3e108_l1s lin3e223_place lin3e35_kap lin3e700_space
 lin3e699_guard lin3e706_single lin3e706_join lin3e709_walk lin3f01_site lin3e112_join lin3f11_walk lin3e714_reserve lin3e787_seed lin3e787_visit
 lin3e504_hist lin3e714_train lin3e707_token lin3f11_child lin3e786_fields lin3e715_saved lin3f19_count lin3f16_older lin3f17_row lin3e93_sweep
 lin3e20_zone lin3e695_law lin3e787_stop lin3f01_guard lin3e705_end lin3e659_bound lin3f40_pay lin3v19_hbot lin3x04_pass lin3x04_exits.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2 lin3e554_source.initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured
 lin3e712_rest.previousGaps rootBottom lin3e716_iter.rearAfter lin3e93_sweep.p4 lin3e111_marg.BQ lin3e653_start.horizonX lin3e653_start.horizonY
 lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL
 lin3e570_row.rowFund lin3e729_caller.returnFields lin3f27_link.rowGrow lin3f27_link.midLow lin3f27_link.rowFront lin3f27_link.botMg
 lin3e653_find.limitAt lin3e653_site.fourthAge.
Definition tightRoot k : Prop := lin3w14_rewind.tightAtC k (lin3e671_law.rootDate k) (markerAt 2 (lin3e671_law.rootDate k)).
Definition childStopT n mode (hh c0:nat) : Prop :=
 let m':=S n in let k:=level n in let q:=lastTurn k in let P:=upperP k in let C:=lin3e671_law.rootDate k in
 forall U h a t g R Fb,
  tailData n q (lastRear k U) mode h a t g R -> (L6K k<=g)%N ->
  h=hh /\ C<q /\
  exists e y obj len,
   lin3f79_base.StepOKL (scE m' Fb) obj len e /\
   (margin 19 (p4 P) KE 0 y 3 e \/ tightRoot k /\ margin 19 (p4 P) KV 0 (S y) 3 e) /\
   turnsLeft m' h*(PK k+3)+S (q-C)*(P+3)+c0<=y /\
   y<=turnsLeft m' h*(PK k+3)+S (q-C)*(P+3)+c0+3+2*P0K k /\
   incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf=obj (den (rootBottom k U) 0inf).
Lemma root_walk_19 k U (f:bool) w s :
 let C:=lin3e671_law.rootDate k in let q:=lastTurn k in let P:=upperP k in
 let L:=wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q in let m:=markerAt 2 C in
 7<=k -> 0<L -> rootFirst k C ->
 64<=w -> w+S (q-C)*(P+3)+m+1+(if f then 1 else 0)<=limit P+L ->
 lin3f17_row.rowAt 19 P f w 3 s ->
 C<q /\ m<=P0K k /\ L<=q /\
 exists obj len e y,lin3f79_base.StepOKL s obj len e /\
  (margin 19 (p4 P) KE 0 y 3 e \/ tightRoot k /\ margin 19 (p4 P) KV 0 (S y) 3 e) /\
  y+L=w+S (q-C)*(P+3)+m+(if f then 1 else 0) /\
  den (lastRear k U) 0inf=obj (den (rootBottom k U) 0inf).
Proof.
 intros C q P L m K Lm First Q Lim A.
 destruct (lin3w14_rewind.root_sweep k K Lm First) as (Cq & Mb & H & Alt & _ & _ & Sw).
 fold C q m in Cq,Mb,Alt,Sw.
 split;[exact Cq|]. split;[exact Mb|]. split.
 { destruct (lin3e715_saved.saved_gaps k q (PeanoNat.Nat.lt_le_incl _ _ K)) as (Len & _). cbv zeta in Len.
   pose proof (older_count k q K) as Oc. rewrite Len in Oc. fold L in Oc.
   assert (Q2:q/2<=q) by (apply Nat.div_le_upper_bound;lia). lia. }
 exact (lin3w14_rewind.rewind_root 19 k U f w s ltac:(lia) K Lm First Q Lim A).
Qed.
Definition tightEnd k (y:nat) e : Prop := margin 19 (p4 (upperP k)) KE 0 y 3 e \/ tightRoot k /\ margin 19 (p4 (upperP k)) KV 0 (S y) 3 e.
Lemma tight_walk k U : let C:=lin3e671_law.rootDate k in let q:=lastTurn k in
 7<=k -> 0<wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q -> rootFirst k C ->
 C<q /\ markerAt 2 C<=P0K k /\ lin3zg_exit.rootWalk k q C (markerAt 2 C) (tightEnd k) (lastRear k U) (rootBottom k U).
Proof.
 intros C q K Lm First. destruct (lin3w14_rewind.root_sweep k K Lm First) as (Cq & Mb & _). split;[exact Cq|]. split;[exact Mb|].
 intros f w s Q Lim A. destruct (root_walk_19 k U f w s K Lm First Q Lim A) as (_ & _ & _ & X). exact X.
Qed.
Theorem exit_tight n U hh cb s0 o1 l1 e0 w c x (I0:side) : let k:=level n in let q:=lastTurn k in let C:=lin3e671_law.rootDate k in
 7<=k -> cb<=4*PK k+9 -> 0<wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q -> rootFirst k C -> 4<=turnsLeft (S n) hh ->
 lin3f79_base.StepOKL s0 o1 l1 e0 -> exitAt x 18 (p4 (upperP k)) w c e0 -> c=3 \/ x=XK /\ c=5 ->
 turnsLeft (S n) hh*(PK k+3)+cb+1<=w<=turnsLeft (S n) hh*(PK k+3)+cb+2+P0K k -> I0=o1 (den (trailRuns (lin3e712_rest.previousGaps k q) (lastRear k U)) 0inf) ->
 C<q /\ lin3zg_exit.reads k (turnsLeft (S n) hh) (S (q-C)) cb (tightEnd k) (rootBottom k U) s0 I0.
Proof.
 intros k q C K7 C0 Lm First U4 Run Mg Cc Sz I. destruct (tight_walk k U K7 Lm First) as (Cq & Mb & Wk). split;[exact Cq|].
 exact (lin3zg_exit.exit_walk k q C _ _ cb _ _ _ K7 C0 (or_introl U4) (turns_small n hh) (last_small k) (Nat.lt_le_incl _ _ Cq) Mb Wk s0 o1 l1 e0 w c x I0 Lm Run Mg (lin3zg_exit.exit_c x c Cc) Sz I).
Qed.
Theorem stopT_of_exit n mode hh cb :
 let k:=level n in let q:=lastTurn k in
 7<=k -> cb<=4*PK k+9 -> 0<wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q ->
 rootFirst k (lin3e671_law.rootDate k) ->
 trailExit n mode hh cb -> 4<=turnsLeft (S n) hh ->
 childStopT n mode hh cb.
Proof.
 intros k q K7 C0 Lm First Ex U4 U h a t g R Fb TD Pay. destruct (Ex _ h a t g R Fb TD Pay) as (-> & e0 & w & c & x & o1 & l1 & Run & Mg & Cc & Sz & I).
 split;[reflexivity|]. exact (exit_tight n U hh cb _ o1 l1 e0 w c x _ K7 C0 Lm First U4 Run Mg Cc Sz I).
Qed.
Theorem child_stopT_two n :
 let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> chooseStop k q=CrossTwo -> tailArith k q CrossTwo ->
 4<=turnsLeft (S n) (19+4*q) ->
 rootFirst k (lin3e671_law.rootDate k) ->
 childStopT n CrossTwo (19+4*q) (2*PK k+4).
Proof.
 intros k q K7 K4 Stop Ar U4 First U h a t g R Fb TD Pay.
 pose proof (lin3zg_exit.two_pos k q K7 eq_refl Stop) as Lm.
 destruct (tight_walk k U K7 Lm First) as (Cq & Mb & Wk).
 destruct (lin3zg_exit.two_walk n _ _ _ _ _ K7 K4 (Nat.lt_le_incl _ _ Cq) Mb Wk h a t g R Fb Stop Ar U4 TD Pay) as (Eh & X). split;[exact Eh|]. split;[exact Cq|exact X].
Qed.
End lin3w14_stop.

Module lin3w24_rootg.
Import lin3e659_bound lin3e663_drift lin3e27_geo lin3e38_sz lin3e38_k2 lin3e83_law lin3e223_place lin3e227_upper lin3e257_measured lin3e259_index
 lin3e504_hist lin3e555_order lin3e573_order lin3e669_origin lin3e9_unit lin3e671_law lin3i20_start lin3e547_product lin3e309_factors lin3w13_rootg
 lin3e695_law.
Local Opaque startMass limitMass root_power base_power kap2K pK AP lin3i04_start.N1 lin3i04_start.N2 cL20 lin3e38_fin.M2K lin3h15_e504_hist.due upperP
 vL capital lowD tollL.
Lemma toll_mass k : (7<=k)%nat -> 3*vL lam2 (kap2K k) (tollL (upperP k))<32*lam2*root_power k.
Proof.
 intro K. pose proof (kap_tiny k (PeanoNat.Nat.lt_le_incl _ _ K)) as A. rewrite limit_form in A.
 pose proof (kap_nn k (PeanoNat.Nat.lt_le_incl _ _ K)) as B. pose proof (reg_row k (PeanoNat.Nat.lt_le_incl _ _ K)) as R.
 rewrite cap_form. pose proof (lin3h78_wide.toll_form _ R) as Tf. pose proof (lin3e38_sz.A_big _ R) as Big. pose proof (Nat2Z.is_nonneg (upperP k)) as Na.
 rewrite m2_form in A. rewrite rp_form.
 pose proof (Z.mul_div_le (4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16)) 4 ltac:(lia)) as D.
 unfold lam2.
 revert A B D Big Na Tf. generalize ((4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16))/4) (4^Z.of_nat (upperP k)) (kap2K k) (Z.of_nat (upperP k)) (tollL (upperP k)).
 clear. intros. lia.
Qed.
Theorem over_toll k C m : (7<=k)%nat -> 64<=pK k -> (m<=C)%nat ->
 lam2*2^37*base_power k<=3*(gainAt lam2 C m*(cL20*4096*Yq k 20 5)) ->
 tollL (upperP k)<=valueAt (lowD k 3) (due k 0%nat) C m.
Proof.
 intros K P J H. destruct (bottom_ready k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V R]. destruct V as (D & _).
 assert (G0:0<=gainAt lam2 C m).
 { unfold gainAt. apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;vm_compute;discriminate. }
 pose proof (mass_mark (lowD k 3) (due k 0%nat) C m D J) as E. rewrite cap_row,mass_row,lam_row in E.
 pose proof (toll_mass k K) as U. rewrite cap_form in U.
 destruct (sharp_start k ltac:(lia) P) as [S Er]. rewrite Er in U.
 assert (B:0<base_power k) by (rewrite bp_form;apply Z.pow_pos_nonneg;lia).
 assert (M:32*lam2*(2^32*base_power k^16)<=3*(gainAt lam2 C m*startMass k)).
 { clear E U Er. set (I:=gainAt lam2 C m) in *. clearbody I. set (m0:=startMass k) in *. clearbody m0.
   set (y:=cL20*4096*Yq k 20 5) in *. clearbody y. set (x:=base_power k) in *. clearbody x.
   assert (P15:0<x^15) by (apply Z.pow_pos_nonneg;lia).
   apply (proj2 (Z.mul_le_mono_pos_r _ _ x B)).
   pose proof (Z.mul_le_mono_nonneg_r _ _ (x^15*x) (Z.lt_le_incl _ _ (Z.mul_pos_pos _ _ P15 B)) H) as H1.
   pose proof (Z.mul_le_mono_nonneg_l _ _ _ G0 S) as S1.
   replace (I*(y*x^16)) with (I*y*(x^15*x)) in S1 by ring.
   replace (32*lam2*(2^32*x^16)*x) with (lam2*2^37*x*(x^15*x)) by ring.
   replace (3*(I*m0)*x) with (3*(I*(m0*x))) by ring. lia. }
 revert E U M. generalize (gainAt lam2 C m*startMass k) (32*lam2*(2^32*base_power k^16)) (valueAt (lowD k 3) (due k 0%nat) C m) (tollL (upperP k)) (kap2K k).
 clear. intros. lia.
Qed.
End lin3w24_rootg.

Module lin3x92_cap.
Import lin3e699_pin lin3e27_geo lin3e38_sz lin3e38_k2 lin3e41_tow lin3e83_law lin3e223_place lin3e227_upper lin3e257_measured lin3e504_hist
 lin3e555_order lin3e573_order lin3e669_origin lin3e9_unit lin3e699_guard lin3e93_sweep lin3i04_start lin3i20_start lin3e309_factors lin3w13_rootg
 lin3e653_find lin3e659_bound.
Local Opaque lin3e547_product.startMass lin3e547_product.limitMass root_power base_power kap2K pK AP N1 N2 cL20 lin3e38_fin.M2K lin3h15_e504_hist.due
 upperP vL capital lowD tollL.
Lemma marker_gone d r u : AP (dP d)<valueAt d r u 0 -> wideMarker d r u=0%nat.
Proof.
 intro H. destruct (boundary_spec (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2)) as (_ & _ & G). fold (wideMarker d r u) in G.
 destruct (Nat.eq_dec (wideMarker d r u) 0);[assumption|].
 specialize (G 0%nat ltac:(lia)). apply Z.leb_le in G. lia.
Qed.
Theorem toll_zero k : (7<=k)%nat -> 64<=pK k ->
 lam2*lam2*2^37*2^pK k<=3*cL20*4096*lin3e699_pin.measured k (lastTurn k) ->
 tollL (upperP k)<=valueAt (lowD k 3) (due k 0%nat) (S (lastTurn k)) 0.
Proof.
 intros K P H. apply (lin3w24_rootg.over_toll k (S (lastTurn k)) 0 K P ltac:(lia)).
 unfold lin3e555_order.gainAt. rewrite Nat.sub_0_r. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r,Z.mul_1_l.
 unfold lin3e699_pin.measured in H. rewrite bp_form.
 set (q:=lastTurn k) in *. clearbody q.
 assert (L0:0<lam2) by (vm_compute;reflexivity).
 assert (E:lam2^Z.of_nat (q+2)=lam2*lam2^Z.of_nat (S q)).
 { replace (Z.of_nat (q+2)) with (Z.succ (Z.of_nat (S q))) by lia. apply Z.pow_succ_r. lia. }
 rewrite E in H. apply (Z.mul_le_mono_pos_l _ _ lam2 L0).
 refine (Z.le_trans _ _ _ (Z.eq_le_incl _ _ _) (Z.le_trans _ _ _ H (Z.eq_le_incl _ _ _)));ring.
Qed.
Local Transparent tollL.
End lin3x92_cap.

Module lin3xf5_mark.
(* the root row at the last turn q has at least two saved markers (so one gap stays behind a lean unit put at S q), and marker 0 at S q is over AP by one test *)
Import lin3e699_pin lin3e27_geo lin3e83_law lin3e257_measured lin3e504_hist lin3e555_order lin3e699_guard lin3e699_bound lin3e696_room lin3e671_law
 lin3e573_order lin3e9_unit lin3e41_tow lin3e223_place lin3e653_find lin3e659_bound.
Local Opaque Z.pow.
Local Transparent lin3e309_factors.base_power pK lin3e309_factors.root_power.
Lemma marker_two d r u : (1<u/2)%nat -> valueAt d r u 0<=AP (dP d) -> valueAt d r u 1<=AP (dP d) -> (1<wideMarker d r u)%nat.
Proof.
 intros U V W. unfold wideMarker.
 destruct (boundary_spec (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2)) as (L & E & Good).
 destruct (boundary_at (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2)) as [|[|w]];[exfalso|exfalso|lia];
  (destruct E as [E|E];[lia|]);apply Z.leb_gt in E;lia.
Qed.
Theorem last_two k : (6<=k)%nat -> 64<=pK k -> (4<=lastTurn k)%nat -> (1<wideMarker (lowD k 3) (due k 0%nat) (lastTurn k))%nat.
Proof.
 intros K P Q4. destruct (turn_spec k K) as (T & _ & All).
 destruct (lastTurn k) as [|p] eqn:E;[exfalso;lia|].
 pose proof (All p (Nat.lt_succ_diag_r p)) as A. unfold turnsOK in A. apply Z.ltb_lt in A. rewrite lin3w02_s16gen.charge_measured in A.
 unfold measured in A. replace (Z.of_nat (p+2)) with (Z.succ (Z.of_nat (S p))) in A by lia.
 rewrite Z.pow_succ_r in A by lia.
 pose proof (lin3w13_rootg.yq_pos k K) as Y.
 assert (X:1000<=lam2^Z.of_nat (S p)).
 { rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. assert (0<lam2^Z.of_nat p) by (apply Z.pow_pos_nonneg;[reflexivity|lia]).
   change lam2 with 68317413376 at 1. lia. }
 assert (N:0<=Yq k 20 5*(lam2*lam2^Z.of_nat (S p))) by (apply Z.mul_nonneg_nonneg;[lia|apply Z.mul_nonneg_nonneg;[vm_compute;discriminate|lia]]).
 apply marker_two;[apply (Nat.div_le_lower_bound (S p) 2 2);lia| |].
 - rewrite lin3w13_rootg.dp_row. apply lin3w13_rootg.under_ap;[exact K|exact P|lia|].
   unfold gainAt. rewrite Nat.sub_0_r. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r,Z.mul_1_l.
   rewrite lin3w13_rootg.bp_form. apply lin3w13_rootg.band_const;[lia|exact X|].
   revert A N. generalize (Yq k 20 5*(lam2*lam2^Z.of_nat (S p))) (2^pK k). clear. intros. lia.
 - rewrite lin3w13_rootg.dp_row. apply lin3w13_rootg.under_ap;[exact K|exact P|lia|].
   assert (G:gainAt lam2 (S p) 1<=4*lam2^Z.of_nat (S p)).
   { unfold gainAt. replace (S p-1)%nat with p by lia. change (Z.of_nat 1) with 1. rewrite Z.pow_1_r,Nat2Z.inj_succ,Z.pow_succ_r by lia.
     assert (0<lam2^Z.of_nat p) by (apply Z.pow_pos_nonneg;[reflexivity|lia]). unfold muL. nia. }
   refine (Z.le_trans _ ((4*lam2^Z.of_nat (S p)+29)*Yq k 20 5*lin3i04_start.N1) _ _ _).
   { apply Z.mul_le_mono_nonneg_r;[rewrite lin3w13_rootg.n1_val;lia|]. apply Z.mul_le_mono_nonneg_r;lia. }
   rewrite lin3w13_rootg.bp_form. apply lin3w13_rootg.band_const;[lia|lia|].
   replace (Yq k 20 5*(lam2*(4*lam2^Z.of_nat (S p)))) with (4*(Yq k 20 5*(lam2*lam2^Z.of_nat (S p)))) by ring.
   revert A N. generalize (Yq k 20 5*(lam2*lam2^Z.of_nat (S p))) (2^pK k). clear. intros. lia.
Qed.
End lin3xf5_mark.
