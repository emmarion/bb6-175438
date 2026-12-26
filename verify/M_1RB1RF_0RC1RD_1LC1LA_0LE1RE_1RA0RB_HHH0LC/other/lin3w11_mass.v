From L3 Require lin3e20_zone lin3e27_geo lin3e302_pure lin3e302_slope lin3e309_factors lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e514_deficit lin3e549_curve lin3e549_second lin3e566_weight lin3e598_upper lin3e83_law lin3e92_inv lin3h78_sharp lin3h87_block lin3w08_pow.
From Coq Require Import Arith Lia ZArith NArith.
From L3 Require Import lin3e20_zone lin3e27_geo lin3e38_lvl lin3e39_inst lin3e83_law lin3e302_pure lin3e309_factors lin3e549_second lin3e549_curve.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque basePrice lin3e305_room.row_scale base_power root_power lin3e547_product.startMass pK factor.
Local Open Scope Z_scope.
Local Opaque lin3e549_normal.accepts lin3e554_source.initialUpper.
From L3 Require Import lin3e566_weight lin3e302_slope lin3e302_pure.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque factor basePrice base_power.
Fixpoint massR (k j:nat) : Z :=
 match j with O => basePrice k | S i => childWeight (PL k (S (S i))) (lamT (S i)) (massR k i) end.
Fixpoint unitR (k j:nat) : Z :=
 match j with O => lin3h87_block.unit2 k | S i => (4^Z.of_nat (PL k (S (S i))))^3*unitR k i end.
Fixpoint KU (k j:nat) : Z :=
 match j with O => lin3h87_block.KHI2 k | S i => 2^34*lamT (S i)^15*KU k i end.
Fixpoint KL (k j:nat) : Z :=
 match j with O => lin3h87_block.KLO2 k | S i => 2^24*1022*lamT (S i)^15*KL k i end.
Definition cR (j:nat) : Z := 2^(36+16*Z.of_nat j).
Fixpoint ev (p:list Z) (t:Z) : Z := match p with nil => 0 | cons a q => a+t*ev q t end.
Fixpoint pad (p q:list Z) : list Z := match p,q with nil,_ => q | _,nil => p | cons a p',cons b q' => cons (a+b) (pad p' q') end.
Definition psc (c:Z) (p:list Z) := List.map (Z.mul c) p.
Fixpoint pmu (p q:list Z) : list Z := match p with nil => nil | cons a p' => pad (psc a q) (cons 0 (pmu p' q)) end.
Fixpoint ppo (p:list Z) (n:nat) : list Z := match n with O => cons 1 nil | S m => pmu p (ppo p m) end.
Lemma ev_pad p : forall q t,ev (pad p q) t=ev p t+ev q t.
Proof. induction p as [|a p IH];intros [|b q] t;cbn [pad ev];try rewrite IH;ring. Qed.
Lemma ev_psc c p t : ev (psc c p) t=c*ev p t.
Proof. induction p as [|a p IH];cbn [psc List.map ev];[ring|]. unfold psc in IH. rewrite IH. ring. Qed.
Lemma ev_pmu p : forall q t,ev (pmu p q) t=ev p t*ev q t.
Proof. induction p as [|a p IH];intros q t;cbn [pmu ev];[ring|]. rewrite ev_pad,ev_psc. cbn [ev]. rewrite IH. ring. Qed.
Lemma ev_ppo p n t : ev (ppo p n) t=ev p t^Z.of_nat n.
Proof.
 induction n as [|n IH];[cbn [ppo ev];change (Z.of_nat 0) with 0;rewrite Z.pow_0_r;ring|].
 cbn [ppo]. rewrite ev_pmu,IH,Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity.
Qed.
Lemma ev_nn p t : 0<=t -> List.forallb (Z.leb 0) p=true -> 0<=ev p t.
Proof.
 intro T. induction p as [|a p IH];intro H;cbn [ev];[lia|]. cbn [List.forallb] in H. apply andb_prop in H. destruct H as [A B].
 apply Z.leb_le in A. pose proof (Z.mul_nonneg_nonneg _ _ T (IH B)). lia.
Qed.
Definition pk (c:Z) : list Z := cons c nil.
Definition pl : list Z := cons 1048576 (cons 1 nil).
Definition pmn (p q:list Z) := pad p (psc (-1) q).
Lemma ev_pmn p q t : ev (pmn p q) t=ev p t-ev q t.
Proof. unfold pmn. rewrite ev_pad,ev_psc. ring. Qed.
Lemma ev_pk c t : ev (pk c) t=c. Proof. unfold pk. cbn [ev]. ring. Qed.
Definition pm := pmn (psc 4 pl) (pk 3).
Definition pN := pmu (pmu pl pm) (pmu pl pm).
Definition pspr := pmu (pad (psc 4 pl) (pk 1)) (pad (pmu pl pm) (pk 1)).
Definition pC3 := psc 262144 (pmu (pmn pN (pk 1)) (pmn (pmu pl (ppo pm 3)) (pmu pm pm))).
Definition pC2 := psc 2048 (pmu (pmn pN (pk 1)) (pmu (pad (pk 1) (psc 4 pl)) (pmu pm pm))).
Definition pC1 := psc 128 (pmu (pmu pm pm) (pmn pN (pk 1))).
Definition pC0 := pad (pad (pmu pl (ppo pm 3)) (pmu (pad (pk 1) (psc 4 pl)) (pmu pm pm))) (pmu (psc 4 pm) pN).
Lemma ev_l l : ev pl (l-1048576)=l. Proof. unfold pl. cbn [ev]. ring. Qed.
Lemma ev_m l : ev pm (l-1048576)=muL l. Proof. unfold pm,muL. rewrite ev_pmn,ev_psc,ev_pk,ev_l. reflexivity. Qed.
Lemma ev_N l : ev pN (l-1048576)=lamNext l. Proof. unfold pN,lamNext. rewrite !ev_pmu,ev_l,ev_m. ring. Qed.
Lemma ev_spr l : ev pspr (l-1048576)=spread l.
Proof. unfold pspr,spread. rewrite ev_pmu,!ev_pad,ev_psc,ev_pmu,ev_pk,ev_l,ev_m. reflexivity. Qed.
Lemma ev_C3 l : ev pC3 (l-1048576)=lin3h78_sharp.C3 l.
Proof. unfold pC3,lin3h78_sharp.C3. rewrite ev_psc,ev_pmu,!ev_pmn,ev_pk,ev_N,!ev_pmu,ev_ppo,ev_l,ev_m. reflexivity. Qed.
Lemma ev_C2 l : ev pC2 (l-1048576)=lin3h78_sharp.C2n l.
Proof. unfold pC2,lin3h78_sharp.C2n. rewrite ev_psc,ev_pmu,ev_pmn,ev_pk,ev_N,!ev_pmu,ev_pad,ev_psc,ev_pk,ev_l,ev_m. reflexivity. Qed.
Lemma ev_C1 l : ev pC1 (l-1048576)=lin3h78_sharp.C1n l.
Proof. unfold pC1,lin3h78_sharp.C1n. rewrite ev_psc,!ev_pmu,ev_pmn,ev_pk,ev_N,ev_m. reflexivity. Qed.
Lemma ev_C0 l : ev pC0 (l-1048576)=lin3h78_sharp.C0 l.
Proof. unfold pC0,lin3h78_sharp.C0. rewrite !ev_pad,!ev_pmu,ev_ppo,ev_pad,!ev_psc,ev_pk,ev_N,ev_l,ev_m. reflexivity. Qed.
Lemma high_poly l : 2^20<=l -> lin3h78_sharp.fHi l<=2^32*l^11.
Proof.
 intro L. change (2^20) with 1048576 in L. assert (T:0<=l-1048576) by lia.
 pose proof (ev_nn (pmn (psc (2^32) (ppo pl 11)) (pmu pspr (pad pC3 pC0))) _ T ltac:(vm_compute;reflexivity)) as H.
 rewrite ev_pmn,ev_psc,ev_ppo,ev_pmu,ev_pad,ev_spr,ev_C3,ev_C0,ev_l in H. apply Z.le_0_sub. exact H.
Qed.
Lemma low_poly l : 2^20<=l -> 2^22*1023*l^11<=lin3h78_sharp.fLo l.
Proof.
 intro L. change (2^20) with 1048576 in L. assert (T:0<=l-1048576) by lia.
 pose proof (ev_nn (pmn (pmu pspr (pmn (pmn pC3 pC2) pC1)) (psc (2^22*1023) (ppo pl 11))) _ T ltac:(vm_compute;reflexivity)) as H.
 rewrite !ev_pmn,ev_psc,ev_ppo,ev_pmu,!ev_pmn,ev_spr,ev_C3,ev_C2,ev_C1,ev_l in H. apply Z.le_0_sub. exact H.
Qed.
Lemma cube_low l : 2^20<=l -> 0<=l^3 /\ 1023*(4*l^4)<=1024*(muL l*l^3) /\ muL l*l^3<=4*l^4.
Proof.
 intro L. change (2^20) with 1048576 in L. assert (A:0<=l^3) by (apply Z.pow_nonneg;lia).
 replace (l^4) with (l*l^3) by ring. unfold muL. split;[exact A|]. split;nia.
Qed.
Lemma step_high P l V : 2^20<=l -> 0<=V -> childWeight P l V<=2^34*l^15*((4^Z.of_nat P)^3*V).
Proof.
 intros L V0. assert (L0:0<=l) by (revert L;change (2^20) with 1048576;lia). destruct (cube_low l L) as (A & _ & B).
 assert (M:0<=muL l) by (unfold muL;revert L;change (2^20) with 1048576;lia).
 assert (N:1<=lamNext l) by (unfold lamNext;revert L M;unfold muL;change (2^20) with 1048576;nia).
 assert (S:0<=spread l) by (unfold spread;apply Z.mul_nonneg_nonneg;[lia|]; pose proof (Z.mul_nonneg_nonneg _ _ L0 M);lia).
 pose proof (proj2 (lin3h78_sharp.factor_bracket P l L0 M N S)) as F. cbv zeta in F.
 unfold childWeight. pose proof (high_poly l L) as H.
 replace (4^Z.of_nat P*4^Z.of_nat P*4^Z.of_nat P) with ((4^Z.of_nat P)^3) in F by ring.
 assert (X:0<=(4^Z.of_nat P)^3) by (apply Z.pow_nonneg;apply Z.pow_nonneg;lia).
 set (x:=(4^Z.of_nat P)^3) in *. set (f:=factor P l) in *. clearbody x f.
 assert (Q:0<=muL l*(l^3*V)) by (apply Z.mul_nonneg_nonneg;[exact M|apply Z.mul_nonneg_nonneg;assumption]).
 apply (Z.le_trans _ (2^32*l^11*x*(muL l*(l^3*V)))).
 - apply Z.mul_le_mono_nonneg_r;[exact Q|]. refine (Z.le_trans _ _ _ F _). apply Z.mul_le_mono_nonneg_r;assumption.
 - replace (2^34*l^15*(x*V)) with ((2^32*l^11*x*V)*(4*l^4)) by (change (2^34) with (4*2^32);ring).
   replace (2^32*l^11*x*(muL l*(l^3*V))) with ((2^32*l^11*x*V)*(muL l*l^3)) by ring.
   apply Z.mul_le_mono_nonneg_l;[|exact B].
   apply Z.mul_nonneg_nonneg;[|exact V0]. apply Z.mul_nonneg_nonneg;[|exact X]. apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia.
Qed.
Lemma step_low P l V : 2^20<=l -> 0<=V -> 2^24*1022*l^15*((4^Z.of_nat P)^3*V)<=childWeight P l V.
Proof.
 intros L V0. assert (L0:0<=l) by (revert L;change (2^20) with 1048576;lia). destruct (cube_low l L) as (A & B & _).
 assert (M:0<=muL l) by (unfold muL;revert L;change (2^20) with 1048576;lia).
 assert (N:1<=lamNext l) by (unfold lamNext;revert L M;unfold muL;change (2^20) with 1048576;nia).
 assert (S:0<=spread l) by (unfold spread;apply Z.mul_nonneg_nonneg;[lia|]; pose proof (Z.mul_nonneg_nonneg _ _ L0 M);lia).
 pose proof (proj1 (lin3h78_sharp.factor_bracket P l L0 M N S)) as F. cbv zeta in F.
 unfold childWeight. pose proof (low_poly l L) as H.
 replace (4^Z.of_nat P*4^Z.of_nat P*4^Z.of_nat P) with ((4^Z.of_nat P)^3) in F by ring.
 assert (X:0<=(4^Z.of_nat P)^3) by (apply Z.pow_nonneg;apply Z.pow_nonneg;lia).
 set (x:=(4^Z.of_nat P)^3) in *. set (f:=factor P l) in *. clearbody x f.
 assert (Q:0<=muL l*(l^3*V)) by (apply Z.mul_nonneg_nonneg;[exact M|apply Z.mul_nonneg_nonneg;assumption]).
 apply (Z.le_trans _ (2^22*1023*l^11*x*(muL l*(l^3*V)))).
 - assert (E0:0<=2^12*l^11*x*V) by (apply Z.mul_nonneg_nonneg;[|exact V0];apply Z.mul_nonneg_nonneg;[|exact X];apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia).
   assert (I0:0<=l^4) by (apply Z.pow_nonneg;exact L0).
   replace (2^24*1022*l^15*(x*V)) with ((2^12*l^11*x*V)*(1022*1024*(4*l^4))) by (change (2^24) with (4*1024*2^12);ring).
   replace (2^22*1023*l^11*x*(muL l*(l^3*V))) with ((2^12*l^11*x*V)*(1023*(1024*(muL l*l^3)))) by (change (2^22) with (1024*2^12);ring).
   apply Z.mul_le_mono_nonneg_l;[exact E0|]. lia.
 - apply Z.mul_le_mono_nonneg_r;[exact Q|]. refine (Z.le_trans _ _ _ _ F). apply Z.mul_le_mono_nonneg_r;assumption.
Qed.
Lemma lam_big i : 2^20<=lamT i.
Proof.
 induction i as [|i IH];[vm_compute;discriminate|]. cbn [lamT]. unfold lamNext,muL. change (2^20) with 1048576 in *. nia.
Qed.
Lemma lam_nn i : 0<=lamT i. Proof. pose proof (lin3w08_pow.lamT_low i). lia. Qed.
Lemma unitR_nn k j : 0<=unitR k j.
Proof.
 induction j as [|j IH];cbn [unitR];[apply lin3h87_block.unit2_nonneg|].
 apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;apply Z.pow_nonneg;lia|exact IH].
Qed.
Theorem size_unit k j : 4^Z.of_nat (PL k (S (S j)))=cR j*unitR k j*base_power k.
Proof.
 induction j as [|j IH].
 - cbn [unitR]. pose proof (lin3h87_block.top_unit2 k) as E. change (lin3e514_deficit.upstairs k) with (PL k 2) in E.
   rewrite E. unfold cR. change (2^(36+16*Z.of_nat 0)) with 68719476736. ring.
 - change (PL k (S (S (S j)))) with (Pnx (PL k (S (S j)))). rewrite lin3h78_sharp.pow_next. cbn [unitR].
   assert (C:cR (S j)=65536*cR j).
   { unfold cR. replace (36+16*Z.of_nat (S j)) with (16+(36+16*Z.of_nat j)) by lia. rewrite Z.pow_add_r by lia. reflexivity. }
   rewrite C. revert IH. generalize (4^Z.of_nat (PL k (S (S j)))). intros X E.
   replace (X^4) with (X^3*X) by ring. rewrite E at 2. ring.
Qed.
Lemma massR_pos k j : (6<=k)%nat -> 0<massR k j.
Proof.
 intro K. induction j as [|j IH];cbn [massR];[exact (base_positive k K)|].
 exact (lin3e598_upper.child_positive _ _ _ (lin3e40_w4.lamT_ge _) IH).
Qed.
Lemma KU_nn k j : (6<=k)%nat -> 2^9<=base_power k -> 0<=KU k j.
Proof.
 intros K W. induction j as [|j IH];cbn [KU].
 - unfold lin3h87_block.KHI2. assert (Y:0<Yq k 20 5) by (apply lin3e92_inv.Yq_pos;[lia|lia|unfold lin3e92_inv.expOK;lia]).
   apply Z.mul_nonneg_nonneg;[vm_compute;discriminate|]. apply Z.mul_nonneg_nonneg;[vm_compute;discriminate|].
   apply Z.mul_nonneg_nonneg;[vm_compute;discriminate|lia].
 - apply Z.mul_nonneg_nonneg;[|exact IH]. apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;apply lam_nn].
Qed.
Theorem mass_bracket k j : (6<=k)%nat -> 2^9<=base_power k -> KL k j*unitR k j<=massR k j<=KU k j*unitR k j.
Proof.
 intros K W. induction j as [|j [IL IH]];[exact (lin3h87_block.base_bracket k K W)|]. cbn [massR unitR KU KL].
 pose proof (Z.lt_le_incl _ _ (massR_pos k j K)) as V. set (P:=PL k (S (S j))). pose proof (lam_big (S j)) as L.
 assert (X:0<=(4^Z.of_nat P)^3) by (apply Z.pow_nonneg;apply Z.pow_nonneg;lia).
 assert (I:0<=lamT (S j)^15) by (apply Z.pow_nonneg;apply lam_nn).
 split.
 - refine (Z.le_trans _ _ _ _ (step_low P _ _ L V)).
   replace (2^24*1022*lamT (S j)^15*KL k j*((4^Z.of_nat P)^3*unitR k j)) with (2^24*1022*lamT (S j)^15*((4^Z.of_nat P)^3*(KL k j*unitR k j))) by ring.
   apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg;[lia|exact I]|]. apply Z.mul_le_mono_nonneg_l;assumption.
 - refine (Z.le_trans _ _ _ (step_high P _ _ L V) _).
   replace (2^34*lamT (S j)^15*KU k j*((4^Z.of_nat P)^3*unitR k j)) with (2^34*lamT (S j)^15*((4^Z.of_nat P)^3*(KU k j*unitR k j))) by ring.
   apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg;[lia|exact I]|]. apply Z.mul_le_mono_nonneg_l;assumption.
Qed.
