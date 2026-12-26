From L3 Require lin3e27_geo lin3e309_factors lin3e39_inst lin3e555_order lin3e83_law lin3e92_inv lin3ex7_pow lin3h87_block lin3w07_sharp lin3w08_pow lin3w11_mass lin3w11_rows.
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
From L3 Require Import lin3e39_inst lin3e92_inv lin3e83_law.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e716_iter.rearAfter lin3e653_start.horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e653_start.horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund lin3e729_caller.returnFields lin3f27_link.rowGrow lin3f27_link.midLow lin3f27_link.rowFront lin3f27_link.botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
From L3 Require Import lin3e555_order lin3e309_factors lin3w11_mass lin3w11_rows.
Section WidthS.
Context {wdt:lin3ex7_pow.Width}.
From L3 Require Import lin3ex7_pow.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation gainAt := lin3e555_order.gainAt.
Local Opaque lamT lin3e549_second.basePrice Z.pow.
Lemma lam_step i : lamT (S i)=lamNext (lamT i). Proof. reflexivity. Qed.
Definition mxU (f:fl) : fl := if snd f=?0 then (Z.max 0 (4*fst f-3),0) else muU f.
Fixpoint lxU (i:nat) : fl := match i with O => upN (lam2,0) | S j => let f:=lxU j in let h:=mulU f (mxU f) in mulU h h end.
Lemma mxU_ok x f : UB x f -> UB (muL x) (mxU f).
Proof.
 intro H. unfold mxU. destruct (snd f=?0) eqn:E;[|apply muU_ok;exact H]. apply Z.eqb_eq in E.
 destruct H as ((A & B) & H). unfold val in H. rewrite E,Z.pow_0_r in H. unfold UB,okf,val. cbn [fst snd]. rewrite Z.pow_0_r. unfold muL. lia.
Qed.
Lemma lxU_ok i : UB (lamT i) (lxU i).
Proof.
 induction i as [|i IH];[apply UB_const;vm_compute;discriminate|]. pose proof (lamT_low i) as L. assert (L1:0<=lamT i) by lia.
 assert (M:0<=muL (lamT i)) by (unfold muL;lia).
 assert (P:0<=lamT i*muL (lamT i)) by (apply Z.mul_nonneg_nonneg;lia).
 pose proof (mulU_ok _ _ _ _ L1 M IH (mxU_ok _ _ IH)) as H.
 pose proof (mulU_ok _ _ _ _ P P H H) as H2. cbn [lxU]. cbv zeta.
 replace (lamT (S i)) with (lamT i*muL (lamT i)*(lamT i*muL (lamT i))) by (rewrite lam_step;unfold lamNext;ring). exact H2.
Qed.
Definition zpU (f:fl) (e:Z) : fl := match e with Zpos p => powU f p | _ => (1,0) end.
Definition zpD (f:fl) (e:Z) : fl := match e with Zpos p => powD f p | _ => (1,0) end.
Definition decD (f:fl) : fl := (Z.max 0 (fst f-1),snd f).
Fixpoint kU (k j:nat) : fl := match j with O => upN (KU k 0,0) | S i => mulU (mulU (1,34) (powU (lxU (S i)) 15)) (kU k i) end.
Fixpoint kL (k j:nat) : fl := match j with O => dnN (KL k 0,0) | S i => mulD (mulD (1022,24) (powD (lamD (S i)) 15)) (kL k i) end.
Definition topD (j:nat) (X:Z) : fl := mulD (mulD (decD (lamD (S j))) (1,36+16*Z.of_nat j)) (1,X).
Definition topU (j:nat) (X:Z) : fl := mulU (mulU (lxU (S j)) (1,36+16*Z.of_nat j)) (1,X).
Definition gU (j:nat) (U I:Z) : fl := mulU (zpU (mxU (lxU (S j))) I) (zpU (lxU (S j)) (U-I)).
Definition gD (j:nat) (U I:Z) : fl := mulD (zpD (muD (lamD (S j))) I) (zpD (lamD (S j)) (U-I)).
Definition leS (f g:fl) : bool :=
 if snd f<=?snd g then fst f<=?fst g*2^(lin3ex7_pow.capS (snd g-snd f)) else lin3ex7_pow.capB (snd f-snd g) && (fst f*2^(snd f-snd g)<=?fst g).
Definition safeT (k j:nat) (H X:Z) : bool := (0<=?X) && leS (mulU (4097,0) (mulU (gU j H (H/2)) (kU k j))) (mulD (1,10) (topD j X)).
Definition zeroT (k j:nat) (U X:Z) : bool := (0<=?X) && leS (mulU (1,12) (mulU (zpU (lxU (S j)) U) (kU k j))) (mulD (4095,3) (topD j X)).
Definition highT (k j:nat) (U I X:Z) : bool := (0<=?X) && leS (mulU (1,4) (topU j X)) (mulD (gD j U I) (kL k j)).
Lemma leS_leF f g : 0<=fst g -> leS f g=true -> leF f g=true.
Proof.
 unfold leS,leF. intros G. destruct (snd f<=?snd g) eqn:E;intro H.
 - apply Z.leb_le in E. apply Z.leb_le in H. apply Z.leb_le. refine (Z.le_trans _ _ _ H _).
   apply Z.mul_le_mono_nonneg_l;[exact G|]. apply Z.pow_le_mono_r;[reflexivity|apply lin3ex7_pow.capS_le].
 - apply andb_prop in H. exact (proj2 H).
Qed.
Lemma leS_bounds a b f g : UB a f -> LB b g -> leS f g=true -> a<=b.
Proof. intros A B H. exact (le_bounds a b f g A B (leS_leF f g (proj1 (proj1 B)) H)). Qed.
Lemma one_ub : UB 1 (1,0). Proof. exact (UB_two 0 ltac:(lia)). Qed.
Lemma one_lb : LB 1 (1,0). Proof. exact (LB_two 0 ltac:(lia)). Qed.
Lemma zpU_ok x f e : 0<=x -> 0<=e -> UB x f -> UB (x^e) (zpU f e).
Proof. intros X0 E H. destruct e as [|p|p];cbn [zpU];[rewrite Z.pow_0_r;exact one_ub|apply powU_ok;assumption|lia]. Qed.
Lemma zpD_ok x f e : 0<=e -> LB x f -> LB (x^e) (zpD f e).
Proof. intros E H. destruct e as [|p|p];cbn [zpD];[rewrite Z.pow_0_r;exact one_lb|apply powD_ok;assumption|lia]. Qed.
Lemma decD_ok x f : 1<=x -> LB x f -> LB (x-1) (decD f).
Proof.
 intros X1 ((A & B) & H). unfold decD,LB,okf,val in *. cbn [fst snd]. split;[split;lia|].
 pose proof (Z.pow_pos_nonneg 2 (snd f) ltac:(lia) B) as P. destruct (Z.max_spec 0 (fst f-1)) as [[C ->]|[C ->]];nia.
Qed.
Lemma lit_ub c e : 0<=c -> 0<=e -> UB (c*2^e) (c,e). Proof. intros C E. split;[split;assumption|]. unfold val. cbn [fst snd]. lia. Qed.
Lemma lit_lb c e : 0<=c -> 0<=e -> LB (c*2^e) (c,e). Proof. intros C E. split;[split;assumption|]. unfold val. cbn [fst snd]. lia. Qed.
Lemma lam0 i : 0<=lamT i. Proof. pose proof (lamT_low i). lia. Qed.
Lemma mu0 i : 0<=muL (lamT i). Proof. pose proof (lamT_low i). unfold muL. lia. Qed.
Lemma pn x e : 0<=x -> 0<=x^e. Proof. apply Z.pow_nonneg. Qed.
Lemma kU_ok k j : (7<=k)%nat -> UB (KU k j) (kU k j).
Proof.
 intro K. pose proof (lin3w07_sharp.base_big k K) as W. induction j as [|j IH];[apply UB_const;exact (KU_nn k 0 ltac:(lia) W)|].
 cbn [kU KU]. assert (P:0<=lamT (S j)^15) by (apply pn;apply lam0).
 apply mulU_ok;[apply Z.mul_nonneg_nonneg;[apply p2n|exact P]|exact (KU_nn k j ltac:(lia) W)| |exact IH].
 apply mulU_ok;[apply p2n|exact P|apply UB_two;lia|]. exact (powU_ok _ _ 15 (lam0 _) (lxU_ok _)).
Qed.
Lemma KL0_nn k : (7<=k)%nat -> 0<=KL k 0.
Proof.
 intro K. cbn [KL]. unfold lin3h87_block.KLO2.
 assert (Y:0<lin3e83_law.Yq k 20 5) by (apply lin3e92_inv.Yq_pos;[lia|lia|unfold lin3e92_inv.expOK;lia]).
 apply Z.mul_nonneg_nonneg;[vm_compute;discriminate|]. apply Z.mul_nonneg_nonneg;[vm_compute;discriminate|].
 apply Z.mul_nonneg_nonneg;[vm_compute;discriminate|lia].
Qed.
Lemma kL_ok k j : (7<=k)%nat -> LB (KL k j) (kL k j).
Proof.
 intro K. induction j as [|j IH];[apply LB_const;exact (KL0_nn k K)|].
 cbn [kL KL]. apply mulD_ok;[|exact IH]. rewrite (Z.mul_comm (2^24) 1022).
 apply mulD_ok;[apply lit_lb;lia|]. exact (powD_ok _ _ 15 (lamD_ok _)).
Qed.
Lemma base_at k X : pK k=X -> base_power k=2^X. Proof. intros <-. reflexivity. Qed.
Lemma topD_ok k j X : 0<=X -> pK k=X -> LB (topN k j) (topD j X).
Proof.
 intros X0 E. unfold topN,topD,cR. rewrite (base_at k X E).
 apply mulD_ok;[|apply LB_two;exact X0]. apply mulD_ok;[apply decD_ok;[apply lamT_low|apply lamD_ok]|apply LB_two;lia].
Qed.
Lemma topU_ok k j X : 0<=X -> pK k=X -> UB (lamT (S j)*cR j*base_power k) (topU j X).
Proof.
 intros X0 E. unfold topU,cR. rewrite (base_at k X E). pose proof (lam0 (S j)) as L.
 apply mulU_ok;[apply Z.mul_nonneg_nonneg;[exact L|apply p2n]|apply p2n| |apply UB_two;exact X0].
 apply mulU_ok;[exact L|apply p2n|apply lxU_ok|apply UB_two;lia].
Qed.
Lemma gain_at l u i U I : (i<=u)%nat -> Z.of_nat u=U -> Z.of_nat i=I -> gainAt l u i=muL l^I*l^(U-I).
Proof. intros L <- <-. unfold gainAt. rewrite Nat2Z.inj_sub by exact L. reflexivity. Qed.
Lemma gU_ok j u i U I : (i<=u)%nat -> Z.of_nat u=U -> Z.of_nat i=I -> UB (gainAt (lamT (S j)) u i) (gU j U I).
Proof.
 intros L EU EI. rewrite (gain_at _ _ _ _ _ L EU EI). apply mulU_ok;[apply pn;apply mu0|apply pn;apply lam0| |].
 - apply zpU_ok;[apply mu0|lia|apply mxU_ok;apply lxU_ok].
 - apply zpU_ok;[apply lam0|lia|apply lxU_ok].
Qed.
Lemma gD_ok j u i U I : (i<=u)%nat -> Z.of_nat u=U -> Z.of_nat i=I -> LB (gainAt (lamT (S j)) u i) (gD j U I).
Proof.
 intros L EU EI. rewrite (gain_at _ _ _ _ _ L EU EI). apply mulD_ok.
 - apply zpD_ok;[lia|apply muD_ok;[apply lamT_low|apply lamD_ok]].
 - apply zpD_ok;[lia|apply lamD_ok].
Qed.
Lemma gain0 j u i : 0<=gainAt (lamT (S j)) u i.
Proof. unfold gainAt. apply Z.mul_nonneg_nonneg;apply pn;[apply mu0|apply lam0]. Qed.
Theorem safe_test k j h H X : (7<=k)%nat -> pK k=X -> Z.of_nat h=H -> safeT k j H X=true -> safeN k j h.
Proof.
 intros K EX EH T. apply andb_prop in T. destruct T as [X0 T]. apply Z.leb_le in X0. unfold safeN.
 pose proof (KU_nn k j ltac:(lia) (lin3w07_sharp.base_big k K)) as K0.
 apply (leS_bounds _ _ _ _ (mulU_ok 4097 _ _ _ ltac:(lia) (Z.mul_nonneg_nonneg _ _ (gain0 _ _ _) K0) (lit_ub 4097 0 ltac:(lia) ltac:(lia))
   (mulU_ok _ _ _ _ (gain0 _ _ _) K0 (gU_ok j h (h/2) H (H/2) (half_le h) EH ltac:(rewrite Nat2Z.inj_div,EH;reflexivity)) (kU_ok k j K)))
   (mulD_ok _ _ _ _ (LB_two 10 ltac:(lia)) (topD_ok k j X X0 EX)) T).
Qed.
Theorem zero_test k j u U X : (7<=k)%nat -> pK k=X -> Z.of_nat u=U -> zeroT k j U X=true -> zeroN k j u.
Proof.
 intros K EX EH T. apply andb_prop in T. destruct T as [X0 T]. apply Z.leb_le in X0. unfold zeroN. assert (U0:0<=U) by lia. rewrite EH.
 pose proof (KU_nn k j ltac:(lia) (lin3w07_sharp.base_big k K)) as K0. pose proof (pn (lamT (S j)) U (lam0 _)) as L0.
 change 4096 with (2^12). replace (4095*(8*topN k j)) with (4095*2^3*topN k j) by (change (2^3) with 8;ring).
 apply (leS_bounds _ _ _ _ (mulU_ok _ _ _ _ (p2n 12) (Z.mul_nonneg_nonneg _ _ L0 K0) (UB_two 12 ltac:(lia))
   (mulU_ok _ _ _ _ L0 K0 (zpU_ok _ _ _ (lam0 _) U0 (lxU_ok _)) (kU_ok k j K)))
   (mulD_ok _ _ _ _ (lit_lb 4095 3 ltac:(lia) ltac:(lia)) (topD_ok k j X X0 EX)) T).
Qed.
Theorem high_test k j u i U I X : (7<=k)%nat -> pK k=X -> Z.of_nat u=U -> Z.of_nat i=I -> (i<=u)%nat -> highT k j U I X=true -> highN k j u i.
Proof.
 intros K EX EU EI L T. apply andb_prop in T. destruct T as [X0 T]. apply Z.leb_le in X0. unfold highN.
 assert (N:0<=lamT (S j)*cR j*base_power k).
 { apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;[apply lam0|apply p2n]|apply p2n]. }
 apply (leS_bounds _ _ _ _ (mulU_ok _ _ _ _ (p2n 4) N (UB_two 4 ltac:(lia)) (topU_ok k j X X0 EX))
   (mulD_ok _ _ _ _ (gD_ok j u i U I L EU EI) (kL_ok k j K)) T).
Qed.
End WidthS.
