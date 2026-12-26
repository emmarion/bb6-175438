From L3 Require lin3e27_geo lin3e309_factors lin3e39_inst lin3e555_order lin3e699_pin lin3e83_law lin3ex7_c_w11_tests lin3ex7_c_w48_fast lin3ex7_c_y03_num lin3ex7_exact lin3ex7_pow lin3w07_sharp lin3w08_pow lin3w11_mass lin3w11_rows.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e555_order.
Local Open Scope nat_scope.
Local Opaque lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e83_law lin3e699_pin.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e716_iter.rearAfter lin3e653_start.horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e653_start.horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund lin3e729_caller.returnFields lin3f27_link.rowGrow lin3f27_link.midLow lin3f27_link.rowFront lin3f27_link.botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
From L3 Require Import lin3e555_order lin3e309_factors lin3w11_mass lin3w11_rows lin3ex7_pow lin3ex7_c_w11_tests lin3ex7_c_y03_num lin3ex7_exact.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation measured := lin3e699_pin.measured.
Local Opaque lamT lin3e549_second.basePrice Z.pow lin3e671_law.rootDate lin3e699_guard.lastTurn pK lin3e35_kap.P0K Yq.
Section Sound.
Context {wdt:Width}.
Theorem le_sound k Q c a : (7<=k)%nat -> 1<=Q -> 0<=c -> 0<=a -> leT k Q c a=true -> c*measured k (Z.to_nat Q)<=a*2^pK k.
Proof. intros K Q1 C A. exact (le_ok k Q K Q1 c a C A). Qed.
Theorem ge_sound k Q c a : (7<=k)%nat -> 1<=Q -> 0<=c -> 0<=a -> geT k Q c a=true -> a*2^pK k<=c*measured k (Z.to_nat Q).
Proof. intros K Q1 C A. exact (ge_ok k Q K Q1 c a C A). Qed.
End Sound.
Section Exact.
Variables (S0:Z) (S1:(S0<=?1073741808)=true).
Local Notation ex := (lin3ex7_exact.ex S0 S1).
Local Notation wd := (lin3ex7_exact.wd S0 S1).
Local Existing Instance lin3ex7_exact.ex.
Lemma le_ex f g : okf f -> okf g -> val f<=val g -> @leS ex f g=true.
Proof.
 intros (F & A) (G & B) H. unfold leS,val,capS,capB in *. cbn [wB lin3ex7_exact.ex]. destruct (Z.leb_spec (snd f) (snd g)) as [L|L].
 - apply Z.leb_le. pose proof (Z.pow_pos_nonneg 2 (snd f) eq_refl A) as P. replace (snd g) with (snd g-snd f+snd f) in H by ring. rewrite Z.pow_add_r,Z.mul_assoc in H by lia.
   exact (proj2 (Z.mul_le_mono_pos_r _ _ _ P) H).
 - cbn [andb]. apply Z.leb_le. pose proof (Z.pow_pos_nonneg 2 (snd g) eq_refl B) as P. replace (snd f) with (snd f-snd g+snd g) in H by ring. rewrite Z.pow_add_r,Z.mul_assoc in H by lia.
   exact (proj2 (Z.mul_le_mono_pos_r _ _ _ P) H).
Qed.
Lemma le_ex_b x y f g : LB x f -> UB y g -> x<=y -> @leS ex f g=true.
Proof. intros (F & A) (G & B) H. apply le_ex;[exact F|exact G|]. lia. Qed.
Lemma mulU_lb x y f g : LB x f -> LB y g -> LB (x*y) (@mulU ex f g). Proof. exact (@mulD_ok ex x y f g). Qed.
Lemma mulD_ub x y f g : 0<=x -> 0<=y -> UB x f -> UB y g -> UB (x*y) (@mulD ex f g). Proof. exact (@mulU_ok ex x y f g). Qed.
Lemma const_lb c : 0<=c -> LB c (@upN ex (c,0)). Proof. exact (@LB_const ex c). Qed.
Lemma const_ub c : 0<=c -> UB c (@dnN ex (c,0)). Proof. exact (@UB_const ex c). Qed.
Lemma zpU_lb x f e : 0<=e -> LB x f -> LB (x^e) (@zpU ex f e). Proof. exact (@zpD_ok ex x f e). Qed.
Lemma zpD_ub x f e : 0<=x -> 0<=e -> UB x f -> UB (x^e) (@zpD ex f e). Proof. exact (@zpU_ok ex x f e). Qed.
Lemma powU_lb x f p : LB x f -> LB (x^Zpos p) (@powU ex f p). Proof. exact (@powD_ok ex x f p). Qed.
Lemma powD_ub x f p : 0<=x -> UB x f -> UB (x^Zpos p) (@powD ex f p). Proof. exact (@powU_ok ex x f p). Qed.
Theorem le_exact k Q c a : (7<=k)%nat -> 1<=Q -> 0<=c -> 0<=a -> @leT ex k Q c a=true <-> c*measured k (Z.to_nat Q)<=a*2^pK k.
Proof.
 intros K Q1 C A. split;[exact (@le_sound ex k Q c a K Q1 C A)|]. intro H. rewrite (meter_form k Q Q1 c) in H. rewrite (scale_ok k) in H. unfold leT. rewrite lin3ex7_c_w48_fast.leZ_eq.
 refine (le_ex_b _ _ _ _ _ _ H).
 - apply mulU_lb;[apply zpU_lb;[lia|apply const_lb;exact lam2_nn]|apply const_lb;exact (cy_nn k K c C)].
 - exact (mulD_ub _ _ _ _ A (Z.pow_nonneg 2 _ ltac:(discriminate)) (const_ub _ A) (UB_two _ (scale_nn k))).
Qed.
Theorem ge_exact k Q c a : (7<=k)%nat -> 1<=Q -> 0<=c -> 0<=a -> @geT ex k Q c a=true <-> a*2^pK k<=c*measured k (Z.to_nat Q).
Proof.
 intros K Q1 C A. split;[exact (@ge_sound ex k Q c a K Q1 C A)|]. intro H. rewrite (meter_form k Q Q1 c) in H. rewrite (scale_ok k) in H. unfold geT. rewrite lin3ex7_c_w48_fast.leZ_eq.
 refine (le_ex_b _ _ _ _ _ _ H).
 - exact (mulU_lb _ _ _ _ (const_lb _ A) (LB_two _ (scale_nn k))).
 - apply mulD_ub;[apply Z.pow_nonneg;exact lam2_nn|exact (cy_nn k K c C)|apply zpD_ub;[exact lam2_nn|lia|apply const_ub;exact lam2_nn]|apply const_ub;exact (cy_nn k K c C)].
Qed.
Theorem le_complete k Q c a : (7<=k)%nat -> 1<=Q -> 0<=c -> 0<=a -> c*measured k (Z.to_nat Q)<=a*2^pK k -> exists M,forall W,M<=W -> @leT (wd W) k Q c a=true.
Proof. intros K Q1 C A H. apply (le_exact k Q c a K Q1 C A) in H. destruct (leT_ev S0 S1 k Q c a) as (M & E). exists M. intros W U. cbv beta in E. rewrite (E W U). exact H. Qed.
Theorem ge_complete k Q c a : (7<=k)%nat -> 1<=Q -> 0<=c -> 0<=a -> a*2^pK k<=c*measured k (Z.to_nat Q) -> exists M,forall W,M<=W -> @geT (wd W) k Q c a=true.
Proof. intros K Q1 C A H. apply (ge_exact k Q c a K Q1 C A) in H. destruct (geT_ev S0 S1 k Q c a) as (M & E). exists M. intros W U. cbv beta in E. rewrite (E W U). exact H. Qed.
Lemma lamNext_mu x : lamNext x=x*muL x*(x*muL x). Proof. unfold lamNext. ring. Qed.
Lemma lxU_ex i : @lxU ex i=(lamT i,0).
Proof.
 induction i as [|i IH];[reflexivity|]. cbn [lxU]. cbv zeta. rewrite IH. pose proof (lamT_low i) as L. rewrite lam_step,lamNext_mu.
 assert (M:mxU (lamT i,0)=(muL (lamT i),0)) by (unfold mxU;cbn [fst snd];rewrite Z.eqb_refl;f_equal;unfold muL;lia).
 rewrite M. unfold mulU,mulF. cbn [wB lin3ex7_exact.ex fst snd]. f_equal.
Qed.
Lemma lamD_ex i : @lamD ex i=(lamT i,0).
Proof.
 induction i as [|i IH];[reflexivity|]. cbn [lamD]. unfold nextD. cbv zeta. rewrite IH. pose proof (lamT_low i) as L. rewrite lam_step,lamNext_mu.
 assert (M:muD (lamT i,0)=(muL (lamT i),0)) by (unfold lin3w08_pow.muD;cbn [fst snd];destruct (Z.leb_spec 3 (4*lamT i));[f_equal;unfold muL;lia|lia]).
 rewrite M. unfold mulD,mulF. cbn [wB lin3ex7_exact.ex fst snd]. f_equal.
Qed.
Lemma one_val x : 0<=x -> UB x (x,0) /\ LB x (x,0).
Proof. intro X. unfold UB,LB,okf,val. cbn [fst snd]. rewrite Z.pow_0_r. lia. Qed.
Lemma lx_lb i : LB (lamT i) (@lxU ex i). Proof. rewrite lxU_ex. exact (proj2 (one_val _ (lam0 i))). Qed.
Lemma ld_ub i : UB (lamT i) (@lamD ex i). Proof. rewrite lamD_ex. exact (proj1 (one_val _ (lam0 i))). Qed.
Lemma mx_lb i : LB (muL (lamT i)) (mxU (@lxU ex i)).
Proof. rewrite lxU_ex. pose proof (lamT_low i). unfold mxU. cbn [fst snd]. rewrite Z.eqb_refl. unfold LB,okf,val,muL. cbn [fst snd]. rewrite Z.pow_0_r. lia. Qed.
Lemma md_ub i : UB (muL (lamT i)) (muD (@lamD ex i)).
Proof. rewrite lamD_ex. pose proof (lamT_low i). unfold lin3w08_pow.muD. cbn [fst snd]. destruct (Z.leb_spec 3 (4*lamT i));[|lia]. unfold UB,okf,val,muL. cbn [fst snd]. rewrite Z.pow_0_r. lia. Qed.
Lemma dec_ub i : UB (lamT i-1) (decD (@lamD ex i)).
Proof. rewrite lamD_ex. pose proof (lamT_low i). unfold decD,UB,okf,val. cbn [fst snd]. rewrite Z.pow_0_r. lia. Qed.
Lemma ku_lb k j : (7<=k)%nat -> LB (KU k j) (@kU ex k j).
Proof.
 intro K. induction j as [|j IH];[apply const_lb;exact (KU_nn k 0 ltac:(lia) (lin3w07_sharp.base_big k K))|].
 cbn [kU KU]. apply mulU_lb;[|exact IH]. apply mulU_lb;[apply LB_two;lia|]. exact (powU_lb _ _ 15 (lx_lb _)).
Qed.
Lemma kl_nn k j : (7<=k)%nat -> 0<=KL k j.
Proof. intro K. induction j as [|j IH];[exact (KL0_nn k K)|]. cbn [KL]. apply Z.mul_nonneg_nonneg;[|exact IH]. apply Z.mul_nonneg_nonneg;[vm_compute;discriminate|apply pn;apply lam0]. Qed.
Lemma kl_ub k j : (7<=k)%nat -> UB (KL k j) (@kL ex k j).
Proof.
 intro K. induction j as [|j IH];[apply const_ub;exact (KL0_nn k K)|].
 cbn [kL KL]. rewrite (Z.mul_comm (2^24) 1022). assert (A:0<=lamT (S j)^15) by (apply pn;apply lam0). assert (B:0<=1022*2^24) by (vm_compute;discriminate).
 apply mulD_ub;[apply Z.mul_nonneg_nonneg;assumption|exact (kl_nn k j K)| |exact IH].
 apply mulD_ub;[exact B|exact A|apply lit_ub;lia|]. exact (powD_ub _ _ 15 (lam0 _) (ld_ub _)).
Qed.
Lemma top_ub k j X : 0<=X -> pK k=X -> UB (topN k j) (@topD ex j X).
Proof.
 intros X0 E. unfold topN,topD,cR. rewrite (base_at k X E). pose proof (lamT_low (S j)) as L. assert (A:0<=lamT (S j)-1) by lia.
 apply mulD_ub;[apply Z.mul_nonneg_nonneg;[exact A|apply p2n]|apply p2n| |apply UB_two;exact X0]. apply mulD_ub;[exact A|apply p2n|apply dec_ub|apply UB_two;lia].
Qed.
Lemma top_lb k j X : 0<=X -> pK k=X -> LB (lamT (S j)*cR j*base_power k) (@topU ex j X).
Proof.
 intros X0 E. unfold topU,cR. rewrite (base_at k X E). apply mulU_lb;[|apply LB_two;exact X0]. apply mulU_lb;[apply lx_lb|apply LB_two;lia].
Qed.
Lemma gu_lb j u i U I : (i<=u)%nat -> Z.of_nat u=U -> Z.of_nat i=I -> LB (gainAt (lamT (S j)) u i) (@gU ex j U I).
Proof.
 intros L EU EI. rewrite (gain_at _ _ _ _ _ L EU EI). apply mulU_lb;(apply zpU_lb;[lia|]);[apply mx_lb|apply lx_lb].
Qed.
Lemma gd_ub j u i U I : (i<=u)%nat -> Z.of_nat u=U -> Z.of_nat i=I -> UB (gainAt (lamT (S j)) u i) (@gD ex j U I).
Proof.
 intros L EU EI. rewrite (gain_at _ _ _ _ _ L EU EI). apply mulD_ub;[apply pn;apply mu0|apply pn;apply lam0| |].
 - apply zpD_ub;[apply mu0|lia|apply md_ub].
 - apply zpD_ub;[apply lam0|lia|apply ld_ub].
Qed.
Lemma x_nn k X : pK k=X -> 0<=X. Proof. intros <-. rewrite (scale_ok k). exact (scale_nn k). Qed.
Lemma top_nn' k j : 0<=topN k j.
Proof. unfold topN,cR. rewrite (base_at k _ eq_refl). pose proof (lamT_low (S j)). apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;[lia|apply p2n]|apply p2n]. Qed.
Theorem safe_exact k j h H X : (7<=k)%nat -> pK k=X -> Z.of_nat h=H -> @safeT ex k j H X=true <-> safeN k j h.
Proof.
 intros K EX EH. split;[exact (safe_test k j h H X K EX EH)|]. intro T. pose proof (x_nn k X EX) as X0. unfold safeT. rewrite (proj2 (Z.leb_le 0 X) X0). cbn [andb].
 refine (le_ex_b _ _ _ _ (mulU_lb _ _ _ _ (lit_lb 4097 0 ltac:(lia) ltac:(lia)) (mulU_lb _ _ _ _ (gu_lb j h (h/2) H (H/2) (Nat.Div0.div_le_upper_bound h 2 h ltac:(lia)) EH ltac:(rewrite Nat2Z.inj_div,EH;reflexivity)) (ku_lb k j K)))
   (mulD_ub _ _ _ _ (p2n 10) (top_nn' k j) (UB_two 10 ltac:(lia)) (top_ub k j X X0 EX)) _). exact T.
Qed.
Theorem zero_exact k j u U X : (7<=k)%nat -> pK k=X -> Z.of_nat u=U -> @zeroT ex k j U X=true <-> zeroN k j u.
Proof.
 intros K EX EH. split;[exact (zero_test k j u U X K EX EH)|]. intro T. pose proof (x_nn k X EX) as X0. unfold zeroT. rewrite (proj2 (Z.leb_le 0 X) X0). cbn [andb].
 unfold zeroN in T. rewrite EH in T. assert (U0:0<=U) by lia. change 4096 with (2^12) in T. replace (4095*(8*topN k j)) with (4095*2^3*topN k j) in T by (change (2^3) with 8;ring).
 refine (le_ex_b _ _ _ _ (mulU_lb _ _ _ _ (LB_two 12 ltac:(lia)) (mulU_lb _ _ _ _ (zpU_lb _ _ _ U0 (lx_lb _)) (ku_lb k j K)))
   (mulD_ub _ _ _ _ (Z.mul_nonneg_nonneg 4095 (2^3) ltac:(lia) (p2n 3)) (top_nn' k j) (lit_ub 4095 3 ltac:(lia) ltac:(lia)) (top_ub k j X X0 EX)) T).
Qed.
Theorem high_exact k j u i U I X : (7<=k)%nat -> pK k=X -> Z.of_nat u=U -> Z.of_nat i=I -> (i<=u)%nat -> @highT ex k j U I X=true <-> highN k j u i.
Proof.
 intros K EX EU EI L. split;[exact (high_test k j u i U I X K EX EU EI L)|]. intro T. pose proof (x_nn k X EX) as X0. unfold highT. rewrite (proj2 (Z.leb_le 0 X) X0). cbn [andb].
 refine (le_ex_b _ _ _ _ (mulU_lb _ _ _ _ (LB_two 4 ltac:(lia)) (top_lb k j X X0 EX)) (mulD_ub _ _ _ _ (gain0 _ _ _) (kl_nn k j K) (gd_ub j u i U I L EU EI) (kl_ub k j K)) T).
Qed.
End Exact.
