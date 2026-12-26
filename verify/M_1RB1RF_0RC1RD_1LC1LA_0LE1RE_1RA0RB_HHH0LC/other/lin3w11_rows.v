From L3 Require lin3e227_upper lin3e27_geo lin3e302_test lin3e304_many lin3e305_room lin3e309_factors lin3e318_ratio lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e41_fin lin3e41_tow lin3e437_six lin3e549_normal lin3e549_second lin3e554_source lin3e555_order lin3e565_tail lin3e566_law lin3e568_cut lin3e570_row lin3e573_order lin3e584_plan lin3e584_row lin3e586_gain lin3e586_orbit lin3e641_begin lin3e648_wide lin3e653_find lin3e653_site lin3e653_start lin3e659_bound lin3e663_drift lin3e695_turn lin3e698_cut lin3e698_second lin3e726_cap lin3e763_facts lin3e768_choose lin3e786_switch lin3e786_test lin3e9_unit lin3f57_third lin3f61_ages lin3f61_toll lin3f68_mark lin3h78_wide lin3i04_rows lin3i12_two lin3i23_rows lin3i43_cut lin3i46_rows lin3w07_sharp lin3w11_mass.
From L3 Require Import lin3e786_test.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e38_lvl lin3e41_tow lin3e227_upper lin3e573_order lin3e659_bound lin3e663_drift.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e555_order.
Local Open Scope nat_scope.
Local Opaque lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
From L3 Require Import lin3e653_find.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
From L3 Require Import lin3e786_switch.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_fin lin3e437_six lin3e554_source lin3e653_start lin3e565_tail lin3e570_row.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e27_geo.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e227_upper lin3e786_switch.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
From L3 Require Import lin3e659_bound lin3e653_find.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e786_switch.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e716_iter.rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e653_start lin3e768_choose.
Import ListNotations.
From L3 Require Import lin3e584_row lin3e786_switch lin3e786_test lin3e695_turn.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
From L3 Require Import lin3e570_row lin3e659_bound lin3e695_turn lin3e566_law lin3e41_fin lin3e40_w4 lin3e663_drift lin3e768_choose lin3f61_toll lin3f61_ages lin3f57_third lin3e653_site lin3e653_find lin3e653_start lin3e565_tail.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow wideMarker valueAt rowPrice tollL rowFund lin3e729_caller.returnFields lin3f27_link.rowGrow lin3f27_link.midLow lin3f27_link.rowFront lin3f27_link.botMg limitAt fourthAge.
From L3 Require Import lin3e763_facts lin3e648_wide lin3e586_orbit lin3e318_ratio lin3e641_begin lin3e555_order lin3e573_order lin3e586_gain lin3e653_find lin3e653_site lin3e38_lvl lin3e40_w4 lin3e41_fin lin3e305_room lin3e698_second lin3e309_factors lin3e568_cut lin3e302_test lin3e304_many lin3f61_toll lin3i04_rows lin3i23_rows lin3i46_rows lin3e566_law lin3e549_second lin3f61_ages lin3w11_mass.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation profile := lin3e584_row.profile.
Local Notation amount := lin3e584_plan.amount.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation capital := lin3e573_order.capital.
Local Notation AP := lin3e9_unit.AP.
Local Opaque lamT kapT basePrice base_power thirdBase KU KL unitR cR tollL Z.pow.
Definition topN k j : Z := (lamT (S j)-1)*cR j*base_power k.
Definition safeN k j h : Prop := 4097*(gainAt (lamT (S j)) h (h/2)*KU k j)<=1024*topN k j.
Definition zeroN k j u : Prop := 4096*(lamT (S j)^Z.of_nat u*KU k j)<=4095*(8*topN k j).
Definition highN k j u i : Prop := 16*(lamT (S j)*cR j*base_power k)<=gainAt (lamT (S j)) u i*KL k j.
Definition isRow k j d r : Prop :=
 LvD d /\ dlam d=lamT (S j) /\ dkap d=kapT k (S j) /\ dP d=PL k (S (S j)) /\ vL (dlam d) (dkap d) r=massR k j.
Lemma mass_profile k z : (7<=k)%nat -> (z+6<=k)%nat -> massR k (S (S z))=totalR (accountAt k z).
Proof.
 intro K. induction z as [|z IH];intro Z0;[reflexivity|].
 rewrite (lin3i46_rows.account_step k z K ltac:(lia)),<-(IH ltac:(lia)). reflexivity.
Qed.
Theorem row_second k : (7<=k)%nat -> isRow k 0 (secondD k) (initialUpper k).
Proof.
 intro K. split;[exact (proj1 (proj1 (lin3e726_cap.second_ready k K)))|]. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 exact (lin3i12_two.second_start k K).
Qed.
Theorem row_third k : (7<=k)%nat -> isRow k 1 (d4K k 0 0 0) (thirdValue k 0).
Proof.
 intro K. split;[exact (lvg4_K k ltac:(lia))|]. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 exact (lin3f61_toll.third_start k K).
Qed.
Theorem row_profile k z : (7<=k)%nat -> (z+6<=k)%nat -> isRow k (S (S z)) (profile k z) (amount k z).
Proof.
 intros K Z0. pose proof (proj1 (profiles k z K ltac:(lia))) as D. split;[exact D|].
 destruct z as [|z].
 - destruct (fourth_credit k (k-7) ltac:(lia)) as (P & Lm & C & _). split;[exact Lm|]. split;[exact C|]. split;[exact P|].
   rewrite (mass_profile k 0 K Z0). exact (eq_sym (fourth_account k K)).
 - pose proof (generated_facts k (S z) (k-6-S z) ltac:(lia) ltac:(lia)) as F.
   destruct (proj1 (proj1 F)) as (P & Lm & C & _). split;[exact Lm|]. split;[exact C|]. split;[exact P|].
   rewrite (mass_profile k (S z) K Z0). exact (eq_sym (account_capital k (S z) (k-6-S z) ltac:(lia) ltac:(lia))).
Qed.
Lemma gain_nn l u i : 2<=l -> 0<=gainAt l u i.
Proof. intro L. unfold gainAt. apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;unfold muL;lia. Qed.
Lemma scale_up (a b g V K0 U T:Z) : 0<=a -> 0<=U -> 0<=g -> V<=K0*U -> a*(g*K0)<=b*T -> a*(g*V)<=b*(T*U).
Proof.
 intros A U0 G HV H. apply (Z.le_trans _ (a*(g*(K0*U)))).
 - apply Z.mul_le_mono_nonneg_l;[exact A|]. apply Z.mul_le_mono_nonneg_l;assumption.
 - replace (a*(g*(K0*U))) with (a*(g*K0)*U) by ring. replace (b*(T*U)) with (b*T*U) by ring. apply Z.mul_le_mono_nonneg_r;assumption.
Qed.
Lemma mass_up k j g a b : (7<=k)%nat -> 0<=a -> 0<=g -> a*(g*KU k j)<=b*topN k j ->
 a*(g*massR k j)<=b*((lamT (S j)-1)*4^Z.of_nat (PL k (S (S j)))).
Proof.
 intros K A G H. pose proof (proj2 (mass_bracket k j ltac:(lia) (lin3w07_sharp.base_big k K))) as B.
 pose proof (scale_up a b g _ _ _ _ A (unitR_nn k j) G B H) as R. rewrite (size_unit k j).
 unfold topN in R. replace ((lamT (S j)-1)*(cR j*unitR k j*base_power k)) with ((lamT (S j)-1)*cR j*base_power k*unitR k j) by ring. exact R.
Qed.
Lemma size_ge k j : (7<=k)%nat -> (976<=PL k (S (S j)))%nat.
Proof. intro K. exact (proj1 (regPL k (S (S j)) ltac:(lia))). Qed.
Lemma size_pow n : (976<=n)%nat -> 65536*(Z.of_nat n+2)<4^Z.of_nat n.
Proof.
 intro N. induction N as [|n N IH];[vm_compute;reflexivity|].
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Lemma top_room t X p : 1<=t -> 0<=p -> 65536*(p+2)<X -> 1024*(t*X)<4097*(t*((X-(12*p+16))/4+1)).
Proof.
 intros T P0 H. pose proof (Z.mul_succ_div_gt (X-(12*p+16)) 4 ltac:(lia)) as D.
 set (q:=(X-(12*p+16))/4) in *. clearbody q. assert (E:1024*X<4097*(q+1)) by lia.
 replace (1024*(t*X)) with (t*(1024*X)) by ring. replace (4097*(t*(q+1))) with (t*(4097*(q+1))) by ring.
 apply Z.mul_lt_mono_pos_l;lia.
Qed.
Lemma safe_core k j h : (7<=k)%nat -> safeN k j h -> gainAt (lamT (S j)) h (h/2)*massR k j<threshold k (S j).
Proof.
 intros K S0. pose proof (lamT_ge (S j)) as L.
 pose proof (mass_up k j _ 4097 1024 K ltac:(lia) (gain_nn _ h (h/2) L) S0) as M.
 pose proof (top_room (lamT (S j)-1) _ (Z.of_nat (PL k (S (S j)))) ltac:(lia) (Nat2Z.is_nonneg _) (size_pow _ (size_ge k j K))) as R.
 pose proof (kap_all k (S j) ltac:(lia)) as Kp. unfold threshold,vL. cbv zeta.
 revert M R Kp. generalize (gainAt (lamT (S j)) h (h/2)*massR k j) ((lamT (S j)-1)*4^Z.of_nat (PL k (S (S j))))
  ((lamT (S j)-1)*((4^Z.of_nat (PL k (S (S j)))-(12*Z.of_nat (PL k (S (S j)))+16))/4+1)) (kapT k (S j)). clear. intros. lia.
Qed.
Lemma zero_alg l x X kp p : 2<=l -> 0<=kp -> 0<=p -> 65536*(p+2)<X -> 4096*((l-1)*x+kp)<=4095*(8*((l-1)*X)) -> x<=8*X-3*p-12.
Proof.
 intros L K P0 H E. assert (A:(l-1)*(4096*x)<=(l-1)*(4095*(8*X))) by lia.
 apply Z.mul_le_mono_pos_l in A;lia.
Qed.
Theorem row_zero k j d r u : (7<=k)%nat -> isRow k j d r -> zeroN k j u -> valueAt d r u 0<=AP (dP d).
Proof.
 intros K (D & El & Ek & Ep & Em) N. pose proof (lamT_ge (S j)) as L.
 pose proof (mass_up k j (lamT (S j)^Z.of_nat u) 4096 (4095*8) K ltac:(lia) ltac:(apply Z.pow_nonneg;lia)
   ltac:(unfold zeroN in N;lia)) as M.
 pose proof (lin3i43_cut.mass_at d r u 0 D (Nat.le_0_l _)) as V. rewrite Em,lin3i43_cut.gain_zero,El,Ek in V. rewrite <-V in M. unfold vL in M.
 rewrite Ep. rewrite (lin3h78_wide.ap_form _ (regPL k (S (S j)) ltac:(lia))).
 apply (zero_alg (lamT (S j)) _ _ (kapT k (S j)) _ L (kap_all k (S j) ltac:(lia)) (Nat2Z.is_nonneg _) (size_pow _ (size_ge k j K))).
 revert M. generalize ((lamT (S j)-1)*4^Z.of_nat (PL k (S (S j)))). clear. intros. lia.
Qed.
Theorem row_wide k j d r u : (7<=k)%nat -> isRow k j d r -> (2<=u)%nat -> zeroN k j u -> (0<wideMarker d r u)%nat.
Proof.
 intros K R U N. apply lin3f68_mark.marker_pos;[apply Nat.div_str_pos;lia|exact (row_zero k j d r u K R N)].
Qed.
Lemma mass_low k j u i : (7<=k)%nat -> highN k j u i ->
 16*(lamT (S j)*4^Z.of_nat (PL k (S (S j))))<=gainAt (lamT (S j)) u i*massR k j.
Proof.
 intros K H. pose proof (proj1 (mass_bracket k j ltac:(lia) (lin3w07_sharp.base_big k K))) as B.
 pose proof (gain_nn _ u i (lamT_ge (S j))) as G. rewrite (size_unit k j). unfold highN in H.
 pose proof (Z.mul_le_mono_nonneg_l _ _ _ G B) as A.
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ (unitR_nn k j) H) as C. refine (Z.le_trans _ _ _ _ A).
 replace (gainAt (lamT (S j)) u i*(KL k j*unitR k j)) with (gainAt (lamT (S j)) u i*KL k j*unitR k j) by ring.
 refine (Z.le_trans _ _ _ (Z.eq_le_incl _ _ _) C). ring.
Qed.
Theorem row_high k j d r u i : (7<=k)%nat -> isRow k j d r -> (i<=u)%nat -> highN k j u i -> tollL (dP d)<=valueAt d r u i.
Proof.
 intros K (D & El & Ek & Ep & Em) I H. apply (lin3i43_cut.toll_at d r u i (massR k j) D).
 - rewrite Ep. exact (regPL k _ ltac:(lia)).
 - rewrite El. exact (lamT_ge _).
 - rewrite El,Ek,Ep. exact (lin3i23_rows.all_constant k (S j) ltac:(lia)).
 - exact I.
 - exact Em.
 - rewrite El,Ep. exact (mass_low k j u i K H).
Qed.
Lemma half_le u : (u/2<=u)%nat. Proof. apply Nat.div_le_upper_bound;lia. Qed.
Theorem row_paid k j d r u : (7<=k)%nat -> isRow k j d r -> highN k j u (u/2) -> tollL (dP d)<=rowPrice d r u.
Proof. intros K R H. exact (row_high k j d r u (u/2) K R (half_le u) H). Qed.
Theorem row_back k j d r u i : (7<=k)%nat -> isRow k j d r -> (i+2<=u/2)%nat -> highN k j u i -> (wideMarker d r u+2<=u/2)%nat.
Proof.
 intros K R I H. pose proof (half_le u) as B. pose proof (row_high k j d r u i K R ltac:(lia) H) as T.
 pose proof (regPL k (S (S j)) ltac:(lia)) as Sz. destruct R as (_ & _ & _ & Ep & _).
 pose proof (toll_ratio _ Sz) as TR. cbv zeta in TR. destruct TR as (_ & _ & Rr & _).
 destruct (lin3e663_drift.reached_bar d r u i ltac:(lia) ltac:(rewrite Ep in *;lia)) as [_ M]. lia.
Qed.
Theorem second_safe k h : (7<=k)%nat -> safeN k 0 h -> lin3e549_normal.accepts k h.
Proof. intros K S0. exact (lin3e698_cut.small_test lam3 h (h/2) (basePrice k) (threshold k 1) (lamT_ge 1) (half_le h) (safe_core k 0 h K S0)). Qed.
Lemma fits_of l T V n a : 2<=l -> (n<=a)%nat -> gainAt l a n*V<T -> fits_weight l T V n a.
Proof.
 intros L J Y. unfold fits_weight. unfold gainAt in Y.
 replace (l^Z.of_nat a) with (l^Z.of_nat n*l^Z.of_nat (a-n)) by (rewrite <-Z.pow_add_r by lia;f_equal;lia).
 replace (muL l^Z.of_nat n*(l^Z.of_nat n*l^Z.of_nat (a-n)*V)) with (l^Z.of_nat n*(muL l^Z.of_nat n*l^Z.of_nat (a-n)*V)) by ring.
 apply Z.mul_lt_mono_pos_l;[apply Z.pow_pos_nonneg;lia|exact Y].
Qed.
Theorem third_safe k h : (7<=k)%nat -> safeN k 1 h -> lin3e568_cut.thirdOK k h.
Proof. intros K S0. exact (fits_of (lamT 2) (threshold k 2) (thirdBase k) (h/2) h (lamT_ge 2) (half_le h) (safe_core k 1 h K S0)). Qed.
Theorem profile_safe k z h : (7<=k)%nat -> (z+6<=k)%nat -> safeN k (S (S z)) h ->
 forall u,(u<=h)%nat -> rowPrice (profile k z) (amount k z) u<=dM (profile k z).
Proof.
 intros K Z0 S0 u U. destruct (row_profile k z K Z0) as (D & El & Ek & Ep & Em).
 assert (M:dM (profile k z)=lin3e586_gain.ceiling (dP (profile k z))) by reflexivity.
 set (d:=profile k z) in *. set (r:=amount k z) in *. clearbody d r.
 apply (proj2 (price_strict _ (dkap d) _ _ (proj1 (proj2 D)))).
 change (capital d (valueAt d r u (u/2))<vL (dlam d) (dkap d) (dM d+1)).
 rewrite mass_mark by (assumption || exact (half_le u)). unfold capital. rewrite Em,M,Ep,El,Ek.
 refine (Z.le_lt_trans _ _ _ _ (safe_core k (S (S z)) h K S0)).
 apply Z.mul_le_mono_nonneg_r;[exact (Z.lt_le_incl _ _ (massR_pos k _ ltac:(lia)))|].
 apply gain_order;[apply lamT_ge|exact (half_le u)|exact (half_le h)|exact U|apply Nat.Div0.div_le_mono;exact U].
Qed.
Theorem second_cut k h : (7<=k)%nat -> safeN k 0 h -> highN k 0 (S h) (S h/2) ->
 horizonX k=S h /\ (forall m,firstTest (secondD k) (initialUpper k) 1 m (horizonX k)) /\ lin3e786_switch.secondToll k=true /\ lin3e786_test.secondOK k=true.
Proof.
 intros K A B. pose proof (row_paid k 0 _ _ (S h) K (row_second k K) B) as P.
 pose proof (computed_second k K) as E. pose proof (proj1 (E h) (second_safe k h K A)) as G.
 assert (U:~(S h<horizonX k)%nat) by (intro T;exact (lin3e698_second.toll_over k (S h) K P (proj2 (E _) T))).
 assert (J:horizonX k=S h) by lia. split;[exact J|].
 assert (T:lin3e786_switch.secondToll k=true) by (unfold lin3e786_switch.secondToll;cbv zeta;apply Z.leb_le;rewrite J;exact P).
 split;[rewrite J;intros m _;exact P|]. split;[exact T|].
 unfold lin3e786_test.secondOK. cbv zeta. rewrite T. reflexivity.
Qed.
Local Transparent horizonY limitAt.
Theorem third_cut k h : (7<=k)%nat -> (S h<thirdLength (horizonX k))%nat -> safeN k 1 h -> highN k 1 (S h) (S h/2) ->
 horizonY k=S h /\ extra k=false /\ tollL (PL k 3)<=rowPrice (d4K k 0 0 0) (thirdValue k 0) (horizonY k).
Proof.
 intros K M A B. pose proof (row_paid k 1 _ _ (S h) K (row_third k K) B) as T. change (dP (d4K k 0 0 0)) with (PL k 3) in T.
 destruct (computed_third k K) as (_ & L & Q).
 assert (Lo:(h<horizonY k)%nat) by (apply (proj1 (Q h ltac:(lia)));exact (third_safe k h K A)).
 assert (Up:~(S h<horizonY k)%nat).
 { intro J. pose proof (limit_spec (d4K k 0 0 0) (thirdValue k 0) (thirdLength (horizonX k))) as (_ & _ & Pr).
   fold (horizonY k) in Pr. specialize (Pr (S h) J). destruct (third_rapid k ltac:(lia)) as (_ & _ & _ & R1 & R2 & _).
   change (dP (d4K k 0 0 0)) with (PL k 3) in R1,R2. lia. }
 assert (E:horizonY k=S h) by lia. split;[exact E|]. rewrite E. split;[apply lin3f61_toll.extra_off;rewrite E;exact T|exact T].
Qed.
Local Opaque horizonY limitAt.
Theorem fourth_cut k h : (7<=k)%nat -> (S h<thirdLength (horizonY k))%nat -> safeN k 2 h -> highN k 2 (S h) (S h/2) ->
 fourthAge k=S h /\ tollL (PL k 4)<=rowPrice (profile k 0) (amount k 0) (S h).
Proof.
 intros K M A B. pose proof (row_profile k 0 K ltac:(lia)) as R. pose proof (row_paid k 2 _ _ (S h) K R B) as T.
 rewrite (proj1 (proj2 (proj2 (proj2 R)))) in T. split;[|exact T].
 exact (lin3i04_rows.fourth_squeeze k (k-7) h ltac:(lia) M (profile_safe k 0 h K ltac:(lia) A) T).
Qed.
Theorem profile_cut k z m h : (7<=k)%nat -> (1<=z)%nat -> (z+6<=k)%nat -> (S h<m)%nat ->
 safeN k (S (S z)) h -> highN k (S (S z)) (S h) (S h/2) ->
 limitAt (profile k z) (amount k z) m=S h /\ tollL (PL k (S (S (S (S z)))))<=rowPrice (profile k z) (amount k z) (S h).
Proof.
 intros K Z1 Z0 M A B. pose proof (row_profile k z K Z0) as R. pose proof (row_paid k (S (S z)) _ _ (S h) K R B) as T.
 rewrite (proj1 (proj2 (proj2 (proj2 R)))) in T. split;[|exact T].
 exact (lin3i23_rows.row_squeeze k z (k-6-z) m h Z1 ltac:(lia) M (profile_safe k z h K Z0 A) T).
Qed.
Theorem profile_tie k z m h : (7<=k)%nat -> (z+6<=k)%nat -> (m<=S h)%nat -> safeN k (S (S z)) h ->
 limitAt (profile k z) (amount k z) m=m.
Proof. intros K Z0 M A. exact (pin_deadline _ _ m h M (profile_safe k z h K Z0 A)). Qed.
