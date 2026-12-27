(* 9 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d31_to_e16_pi e17_to_f74_low e184_to_e227_upper e227_to_e335_child e229_to_e549_four e232_to_e493_land e239_to_e506_start
 e252_to_e391_range e267_to_e581_range e27_to_e28_merge e27_to_e38_up e290_to_e549_weight e305_to_e311_small e308_clock_to_five e308_factor_to_test
 e309_factors_to_numbers e30_to_e40_chk e38_to_e579_speed e39_to_w08_pow e83_to_e89_tokj e89_to_e701_range m1_to_m2_reent.
From L3 Require lin3e309_compare.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e304_scan.
Import lin3e41_tow lin3e38_lvl lin3e38_up lin3e258_forecast lin3e257_free lin3e263_age lin3e259_linked lin3e259_shape lin3e258_scale lin3e257_counts
 lin3e39_inst lin3e283_age lin3e283_scheme lin3e287_clock lin3e287_test lin3e288_table lin3e290_sizes lin3e302_rise lin3e27_geo lin3e303_number
 lin3e303_exact lin3e304_many.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Fixpoint scan ka A b J i n V {struct n} :=
 let B:=row_check ka A b i n J V in
 match n with
 | 0=>B
 | S p=>B /\ scan ka A b J (S i) p
     (upward (PL ka (S i)) (lamT i) (marks A b i n) V)
 end.
Local Opaque vL first_input lin3e257_budget.betweenD row_check lin3e290_peak.fits_at upward lamT PL marks Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul
 Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi
 lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token lin3e257_exit.exitR lin3b1_jump.LpN lin3e93_sweep.p4
 lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e9_inv.mZ lin3e270_range.span.
Theorem scan_equiv n (D:nat->ldat) z Q r s t top ka A b i J :
 let ds:=D 0::row_tail n D in
 TowD ds -> fixedClass (D 0) -> TInv ds (s::t) -> Firstd (D 0) r (rsOf s) ->
 scheduled ds (s::t) z Q top -> on_time n z Q ->
 0<J -> (forall h,numeric_row ka (i+h) (D h)) ->
 z=Stamp (row_mode A b i) n 1 -> Q=row_date b i n ->
 (sized n D z Q r (J*4^S n) <->
   scan ka A b J i n (vL (dlam (D 0)) (dkap (D 0)) r)).
Proof.
 revert D z Q r s t i. induction n as [|n IH];intros D z Q r s t i ds L K T R X W H G Z1 Z2;
 pose proof (G 0) as Num;rewrite Nat.add_0_r in Num.
 - subst z Q. exact (many_turns ka A b i 0 J (D 0) r H (proj1 L) Num).
 - destruct t as [|hi t];[destruct X as [_ X];contradiction|].
   destruct X as [B X]. pose proof (proj1 (proj2 L)) as Ch.
   destruct (link_exists _ _ _ _ _ _ Ch T) as [u Init].
   pose proof (linked_summary (D 0) (D 1) s u r (proj1 L) K (proj1 Init) R) as E.
   destruct (proj2 B) as [C M]. rewrite marker_brief in M. rewrite brief_phase in C.
   pose proof (first_date _ _ _ W) as Z0. cbv zeta in E. rewrite C,M,Z0 in E.
   assert (Inc:first_input (D 0) z Q r=u) by exact (proj2 E).
   assert (Y:J*4^S (S n)/4=J*4^S n).
   { rewrite (Nat.pow_succ_r' 4 (S n)),(Nat.mul_comm 4),Nat.mul_assoc,Nat.div_mul by lia. reflexivity. }
   pose proof (first_weight (D 0) (D 1) s r u (proj1 L) Ch (proj1 T) R (proj1 Init)
     (eq_trans (proj1 (proj2 B)) Z0)) as Transfer.
   rewrite M in Transfer.
   pose proof (IH (fun i=>D (S i)) (over z) (age z Q) u hi t (S i)
     (proj2 (proj2 L)) (proj2 (proj2 (proj2 Ch))) (proj2 (proj2 T))
     (initial_first _ _ _ _ _ Ch Init) X (proj2 W) H) as Next.
   assert (Num1:forall h,numeric_row ka (S i+h) ((fun j=>D (S j)) h)).
   { intro h. replace (S i+h) with (i+S h) by lia. exact (G (S h)). }
   assert (Mode:over z=Stamp (row_mode A b (S i)) n 1).
   { rewrite Z1,<-next_mode. reflexivity. }
   assert (Time:age z Q=row_date b (S i) n).
   { rewrite Z1,Z2,age_lower,next_row_date. reflexivity. }
   specialize (Next Num1 Mode Time).
   cbn [sized scan]. rewrite Y,Inc,Next,Transfer.
   apply both_tests.
   + rewrite Z1,Z2. exact (many_turns ka A b i (S n) J (D 0) r H (proj1 L) Num).
   + assert (Count:countAt (source z) Q=marks A b i (S n)).
     { rewrite Z1,Z2. exact (proj1 (markers_exact _ _ _ _)). }
     rewrite Count,(proj1 Num),(proj1 (proj2 Num)). reflexivity.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP
 lin3e9_inv.mZ lin3e270_range.span.
End lin3e304_scan.

Module lin3e304_prefix.
Import lin3e302_rise lin3e302_positive lin3e27_geo lin3e40_w4 lin3e304_drift lin3e304_scan.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma drift_shrink l C V N t u :
 2<=l -> 0<=V -> (t<=u)%nat -> drift l C V N u -> drift l C V N t.
Proof.
 intros L H K B. unfold drift in *.
 eapply Z.le_lt_trans;[|exact B]. apply Z.mul_le_mono_nonneg_r;[exact H|].
 apply Z.mul_le_mono_nonneg_l.
 - apply Z.pow_nonneg;unfold muL;lia.
 - apply Z.pow_le_mono_r;[pose proof (lamNext_ge l L)|];lia.
Qed.
Local Opaque lamNext lin3e302_pure.factor.
Lemma weight_nonneg P l n V :
 2<=l -> 0<=V -> 0<=upward P l n V.
Proof.
 intros L H. unfold upward. apply Z.div_pos.
 - apply Z.mul_nonneg_nonneg;[|assumption].
   apply Z.mul_nonneg_nonneg;[pose proof (factor_pos P l L);lia|apply Z.pow_nonneg;unfold muL;lia].
 - apply Z.mul_pos_pos;[pose proof (lamNext_ge l L);lia|apply Z.pow_pos_nonneg;lia].
Qed.
Local Opaque lin3e39_inst.lamT upward lin3e304_many.threshold.
Theorem scan_prefix ka A b i n V J K :
 0<=V -> (J<=K)%nat -> scan ka A b K i n V -> scan ka A b J i n V.
Proof.
 revert i V. induction n as [|n IH];intros i V H L;cbn [scan].
 - apply drift_shrink;[apply lamT_ge|exact H|apply Nat.mul_le_mono_r;exact L].
 - intros [T U]. split.
   + eapply drift_shrink;[apply lamT_ge|exact H|apply Nat.mul_le_mono_r;exact L|exact T].
   + apply IH;[apply weight_nonneg;[apply lamT_ge|exact H]|exact L|exact U].
Qed.
Lemma drift_finite l C V N t :
 2<=l -> 0<V -> drift l C V N t -> Z.of_nat t<l^Z.of_nat (S N)*C.
Proof.
 intros L H D. unfold drift in D.
 pose proof (Z.pow_gt_lin_r (lamNext l) (Z.of_nat t) ltac:(pose proof (lamNext_ge l L);lia) ltac:(lia)) as K.
 assert (P:0<muL l^Z.of_nat N) by (apply Z.pow_pos_nonneg;unfold muL;lia).
 eapply Z.lt_le_trans;[exact K|]. eapply Z.le_trans;[|apply Z.lt_le_incl;exact D].
 set (x:=lamNext l^Z.of_nat t) in *. set (y:=muL l^Z.of_nat N) in *.
 assert (x<=y*x) by (clear - K L P x y;nia). clear - H H0 K L P x y;nia.
Qed.
End lin3e304_prefix.

Module lin3e304_cut.
Import lin3e38_lvl lin3e39_inst lin3e302_rise lin3e27_geo lin3e40_w4 lin3e303_number lin3e304_drift lin3e304_many lin3e304_scan lin3e304_prefix.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma cutoff (P:nat->Prop) bound :
 (forall j,P j \/ ~P j) -> (forall j k,j<=k -> P k -> P j) ->
 ~P (S bound) -> exists h,forall j,0<j -> (P j <-> j<=h).
Proof.
 intros D L. induction bound as [|b IH];intro H.
 - exists 0. intros j J. split;[intro K;exfalso;apply H;eapply L;[|exact K];lia|lia].
 - destruct (D (S b)) as [Y|N].
   + exists (S b). intros j J. split.
     * intro K. destruct (le_dec j (S b));[assumption|].
       exfalso. apply H. eapply L;[|exact K];lia.
     * intro K. exact (L j (S b) K Y).
   + exact (IH N).
Qed.
Local Opaque lamT upward threshold marks.
Lemma test_dec ka A b i n J V :
 row_check ka A b i n J V \/ ~row_check ka A b i n J V.
Proof. unfold row_check,drift. destruct (Z_lt_dec (muL (lamT i)^Z.of_nat (marks A b i n)*lamNext (lamT i)^Z.of_nat (J*4^n)*V) (lamT i^Z.of_nat (S (marks A b i n))*threshold ka i));auto. Qed.
Lemma scan_dec ka A b J i n V : scan ka A b J i n V \/ ~scan ka A b J i n V.
Proof.
 revert i V. induction n as [|n IH];intros i V;cbn [scan].
 - apply test_dec.
 - assert (R:row_check ka A b i (S n) J V \/ ~row_check ka A b i (S n) J V)
     by apply test_dec.
   destruct R as [H|H];[|right;intros [U _];contradiction].
   destruct (IH (S i) (upward (PL ka (S i)) (lamT i) (marks A b i (S n)) V)) as [Y|Y].
   + left;exact (conj H Y).
   + right;intros [_ T];contradiction.
Qed.
Theorem scan_cutoff ka A b i n V :
 (0<V)%Z -> exists h,forall J,0<J -> (scan ka A b J i n V <-> J<=h).
Proof.
 intro H. set (U:=(lamT i^Z.of_nat (S (marks A b i n))*threshold ka i)%Z).
 apply (cutoff (fun j=>scan ka A b j i n V) (Z.to_nat U)).
 - intro j. apply scan_dec.
 - intros j k L. apply scan_prefix;[lia|exact L].
 - intro T.
   assert (F:row_check ka A b i n (S (Z.to_nat U)) V).
   { destruct n;[exact T|exact (proj1 T)]. }
   pose proof (drift_finite _ _ _ _ _ (lamT_ge i) H F) as D.
   change (Z.of_nat (S (Z.to_nat U)*4^n)<U)%Z in D.
   assert (L:S (Z.to_nat U)<=S (Z.to_nat U)*4^n).
   { pose proof (Nat.pow_nonzero 4 n ltac:(lia)). nia. }
   lia.
Qed.
End lin3e304_cut.

Module lin3e308_last.
Import lin3e259_block lin3e224_class.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma forward_exp ka A Q a : 2<=A ->
 largeExp ka (indexAt A Q) (waitingAt A Q) ->
 largeExp ka (indexAt A (Q+a)) (waitingAt A (Q+a)).
Proof. unfold largeExp,indexAt,pairsAt,waitingAt. lia. Qed.
End lin3e308_last.

Module lin3e309_limit.
Import lin3e134_tok lin3e38_k2 lin3e38_fin lin3e27_geo lin3e259_block lin3e305_room lin3e309_factors lin3e309_numbers lin3e42_fast.
Local Open Scope Z_scope.
Definition root_limit ka := vL lam2 (kap2K ka) (M2K ka+1).
Lemma root_room ka : (3<=ka)%nat ->
 2^32*root_power ka<root_limit ka.
Proof.
 intro K. pose proof (wide_size _ (proj1 (regA_PL ka 1 K))) as W.
 change (2*D02K ka<=root_power ka) in W.
 pose proof (kap_all ka 0 K) as B. change (0<=kap2K ka) in B.
 assert (E:M2K ka=(root_power ka-D02K ka)/4) by reflexivity.
 assert (P:1<=D02K ka) by (unfold D02K;lia).
 unfold root_limit,vL,lam2. rewrite E. lia.
Qed.
Lemma root_cap ka A Q : 0<=currentR ka A Q ->
 root_limit ka<=2^36*root_power ka+root_value ka A Q.
Proof.
 intro H. assert (E:M2K ka=(root_power ka-D02K ka)/4) by reflexivity.
 assert (P:1<=D02K ka) by (unfold D02K;lia).
 assert (W:0<root_power ka) by (unfold root_power;apply Z.pow_pos_nonneg;lia).
 unfold root_limit,root_value,vL,lam2. rewrite E. lia.
Qed.
Lemma small_mark n : 0<=n<=104 -> muL lam2^n<=2^208*lam2^n.
Proof.
 intro N. transitivity ((4*lam2)^n).
 - apply Z.pow_le_mono_l; unfold muL,lam2;lia.
 - rewrite Z.pow_mul_l by lia. apply Z.mul_le_mono_nonneg_r.
   + apply Z.pow_nonneg;unfold lam2;lia.
   + rewrite lin3e134_tok.pow4_2 by lia. apply Z.pow_le_mono_r;lia.
Qed.
Lemma large_mark n : 104<=n -> 2^207*lam2^n<=muL lam2^n.
Proof.
 intro L. replace n with (104+(n-104)) by lia.
 rewrite !Z.pow_add_r by lia. rewrite Z.mul_assoc.
 apply Z.mul_le_mono_nonneg.
 - apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;unfold lam2;lia.
 - exact (proj1 marker_ratio).
 - apply Z.pow_nonneg;unfold lam2;lia.
 - apply Z.pow_le_mono_l;unfold muL,lam2;lia.
Qed.
End lin3e309_limit.

Module lin3e309_cost.
Import lin3e83_law lin3e224_class lin3e38_k2 lin3e38_fin lin3e27_geo lin3e92_inv lin3e259_block lin3e308_narrow lin3e308_gate lin3e259_index
 lin3e302_test lin3e309_factors lin3e309_compare lin3e257_exit lin3e309_limit.
Local Open Scope Z_scope.
Definition root_fits ka A Q :=
 exitR lam2 (kap2K ka) (currentR ka A Q) (markerAt A Q)<=M2K ka.
Lemma ratio_positive ka A Q : (3<=ka)%nat ->
 largeExp ka (indexAt A Q) (waitingAt A Q) ->
 0<base_power ka /\ 0<root_power ka /\ 0<=root_value ka A Q.
Proof.
 intros K E. assert (X:0<base_power ka) by
  (unfold base_power,pK;apply Z.pow_pos_nonneg;lia).
 assert (P:0<root_power ka) by (unfold root_power;apply Z.pow_pos_nonneg;lia).
 split;[exact X|]. split;[exact P|].
 assert (T:0<meter ka A Q).
 { unfold meter,amount. apply lin3e92_inv.Yq_pos; try lia.
   unfold expOK,largeExp in *. lia. }
 apply (proj2 (Z.mul_le_mono_pos_r _ _ _ X)). rewrite Z.mul_0_l.
 eapply Z.le_trans;[|exact (proj1 (root_ratio _ _ _ K E))].
 apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg|];lia.
Qed.
Lemma power_positive n :
 0<lam2^Z.of_nat n /\ 0<muL lam2^Z.of_nat n.
Proof. split;apply Z.pow_pos_nonneg;unfold muL,lam2;lia. Qed.
Local Opaque kap2K currentR M2K vL base_power root_power meter.
Theorem light_root ka A Q : (3<=ka)%nat ->
 largeExp ka (indexAt A Q) (waitingAt A Q) ->
 (markerAt A Q<=104)%nat -> 2^300*meter ka A Q<=base_power ka ->
 root_fits ka A Q.
Proof.
 intros K E N L. destruct (ratio_positive _ _ _ K E) as (P & X & V).
 unfold root_fits. apply (exact_fit lam2 (kap2K ka) (M2K ka) (currentR ka A Q) (markerAt A Q) ltac:(unfold lam2;lia)).
 exact (safe_ratio _ _ _ _ _ _ _ P X (proj1 (power_positive (markerAt A Q))) (proj2 (power_positive (markerAt A Q))) (root_room _ K) V
  (proj2 (root_ratio _ _ _ K E)) L (small_mark (Z.of_nat (markerAt A Q)) ltac:(clear -N;lia))).
Qed.
Theorem heavy_root ka A Q : (3<=ka)%nat ->
 largeExp ka (indexAt A Q) (waitingAt A Q) -> 0<=currentR ka A Q ->
 (104<=markerAt A Q)%nat -> base_power ka<=2^270*meter ka A Q ->
 ~root_fits ka A Q.
Proof.
 intros K E R N L. destruct (ratio_positive _ _ _ K E) as (P & X & V).
 unfold root_fits. rewrite exact_fit by (unfold lam2;lia). apply Z.le_ngt.
 exact (unsafe_ratio _ _ _ _ _ _ _ P X (proj1 (power_positive (markerAt A Q))) (proj2 (power_positive (markerAt A Q))) (root_cap _ _ _ R) V
  (proj1 (root_ratio _ _ _ K E)) L (large_mark (Z.of_nat (markerAt A Q)) ltac:(clear -N;lia))).
Qed.
End lin3e309_cost.

Module lin3e309_orbit.
Import lin3e83_law lin3e224_class lin3e27_geo lin3e92_inv lin3e227_relay lin3e259_block lin3e308_narrow lin3e308_gate lin3e308_clock lin3e309_factors
 lin3e308_last.
Local Open Scope Z_scope.
Lemma value_factor ka A Q : (3<=ka)%nat ->
 largeExp ka (indexAt A Q) (waitingAt A Q) ->
 root_value ka A Q=magnify ka*(17*meter ka A Q*(5*Bq ka-1)).
Proof.
 intros K E. unfold root_value,currentR,balanceAt,meter,amount.
 rewrite factor_balance,vv_tok;try reflexivity;unfold expOK,largeExp in *;lia.
Qed.
Theorem value_orbit ka A Q a : (3<=ka)%nat -> (2<=A)%nat ->
 largeExp ka (indexAt A Q) (waitingAt A Q) ->
 root_value ka A (Q+a)=lam2^Z.of_nat a*root_value ka A Q.
Proof.
 intros K B E. induction a as [|a IH].
 - rewrite Nat.add_0_r, Nat2Z.inj_0, Z.pow_0_r,Z.mul_1_l. reflexivity.
 - rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
   rewrite <- Z.mul_assoc, <- IH.
   rewrite !value_factor by (try exact K;apply forward_exp;assumption).
   rewrite Nat.add_succ_r, meter_step by (try assumption;apply forward_exp;assumption).
   unfold lam2. generalize (magnify ka), (meter ka A (Q+a)), (Bq ka). intros m y b. ring.
Qed.
End lin3e309_orbit.

Module lin3e309_link.
Import lin3e224_class lin3e38_k2 lin3e27_geo lin3e259_block lin3e259_index lin3e302_test lin3e309_factors lin3e309_limit lin3e255_tick
 lin3e257_measured lin3e263_age lin3e290_peak lin3e309_cost lin3e309_orbit.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque kap2K lin3e38_fin.M2K currentR.
Theorem root_date ka A Q a v h b :
 3<=ka -> 2<=A -> largeExp ka (indexAt A Q) (waitingAt A Q) ->
 (fits_at (lowD ka v) (established A h b) Q (currentR ka A Q) (S a) <->
  root_fits ka A (Q+a)).
Proof.
 intros K L E.
 rewrite weight_criterion by (unfold lowD;apply root_ok;assumption).
 unfold weight_ok. rewrite Nat.sub_1_r. cbn [Nat.pred].
 change ((0<S a -> fits_weight lam2 (root_limit ka) (root_value ka A Q) (markerAt A (Q+a)) a)
  <-> root_fits ka A (Q+a)).
 unfold root_fits,fits_weight. rewrite exact_fit by (unfold lam2;lia).
 fold (root_limit ka) (root_value ka A (Q+a)).
 rewrite (value_orbit _ _ _ a K L E).
 split;[intro F;apply F;lia|auto].
Qed.
Lemma growth_positive l k x y g : (2<=l -> 0<=vL l k x -> 0<=x -> 0<g ->
 vL l k y=g*vL l k x -> 0<=y)%Z.
Proof.
 intros L V X G E. assert (B:(vL l k x<=vL l k y)%Z) by nia.
 unfold vL in B. nia.
Qed.
Theorem current_positive ka A Q a : 3<=ka -> 2<=A ->
 largeExp ka (indexAt A Q) (waitingAt A Q) -> (0<=currentR ka A Q)%Z ->
 (0<=currentR ka A (Q+a))%Z.
Proof.
 intros K L E X.
 exact (growth_positive lam2 (kap2K ka) (currentR ka A Q) (currentR ka A (Q+a)) (lam2^Z.of_nat a)%Z ltac:(unfold lam2;lia)
  (proj2 (proj2 (ratio_positive ka A Q K E))) X
  (proj1 (power_positive a)) (value_orbit _ _ _ a K L E)).
Qed.
End lin3e309_link.

Module lin3e309_five.
Import lin3e224_class lin3e224_guard lin3e38_fin lin3e259_block lin3e308_clock lin3e308_window lin3e308_five lin3e224_margin lin3e221_next
 lin3e259_index lin3e309_numbers lin3e257_measured lin3e263_age lin3e290_peak lin3e309_cost lin3e309_link lin3e223_cycle.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma guard_positive ka A Q : let i:=indexAt A Q in let t:=waitingAt A Q in 3<=ka -> gates ka i t -> margin ka i t ->
 largeExp ka i t -> (0<=currentR ka A Q)%Z.
Proof.
 intros i t K G M E. apply Z.le_trans with (lo2K ka).
 - unfold lo2K. apply N2Z.is_nonneg.
 - exact (proj1 (proj2 (upper_guard ka i t K G M E))).
Qed.
Local Opaque lin3e308_narrow.meter lin3e83_law.pK lin3e38_k2.kap2K currentR root_fits.
Lemma five_nonnegative Q : (0<=currentR 5 8 Q)%Z.
Proof.
 apply (current_positive 5 8 0 Q ltac:(lia) ltac:(lia) (five_exp 0)).
 assert (G:gates 5 (indexAt 8 0) (waitingAt 8 0)) by (apply five_gates;lia).
 assert (M:margin 5 (indexAt 8 0) (waitingAt 8 0)).
 { unfold margin,smallIndex. rewrite five_clock. apply Z.leb_le;vm_compute;reflexivity. }
 exact (guard_positive 5 8 0 ltac:(clear;lia) G M (five_exp 0)).
Qed.
Theorem five_root Q : root_fits 5 8 Q <-> Q<=195.
Proof.
 split.
 - intro T. destruct (le_dec 196 Q) as [L|L];[|clear -L;lia].
   exfalso. refine (heavy_root 5 8 Q ltac:(clear;lia) (five_exp Q) (five_nonnegative Q) _ _ T).
   + unfold markerAt. clear -L.
     assert (B:98<=(Q+1)/2) by (apply Nat.div_le_lower_bound;lia). lia.
   + exact (Z.le_trans _ _ _ after_price
       (Z.mul_le_mono_nonneg_l _ _ (2^270)%Z ltac:(clear;lia) (five_rise 196 Q L))).
 - intro L. refine (light_root 5 8 Q ltac:(lia) (five_exp Q) _ _).
   + unfold markerAt.
     assert (B:(Q+1)/2<99) by (apply Nat.div_lt_upper_bound;lia). lia.
   + exact (Z.le_trans _ _ _ (Z.mul_le_mono_nonneg_l _ _ (2^300)%Z
       ltac:(clear;lia) (five_rise Q 195 L)) before_price).
Qed.
Theorem five_root_prefix v h b Q q :
 fits_at (lowD 5 v) (established 8 h b) Q (currentR 5 8 Q) q <->
 q=0 \/ Q+q<=196.
Proof.
 destruct q as [|a].
 - split;[auto|intro;unfold fits_at;intros F;exfalso;clear -F;lia].
 - rewrite root_date by (try apply five_exp;lia). rewrite five_root. lia.
Qed.
End lin3e309_five.
