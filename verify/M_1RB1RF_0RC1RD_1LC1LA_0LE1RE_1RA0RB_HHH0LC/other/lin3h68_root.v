From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e9_unit lin3e27_geo lin3e35_kap lin3e38_sz lin3e38_lvl lin3e38_k2 lin3e38_fin lin3e41_tow lin3e83_law lin3e223_place lin3e227_upper lin3e257_measured lin3e259_index lin3e309_factors lin3e504_band lin3e546_gate lin3e547_product lin3e547_unit lin3e547_bounds lin3e550_scale lin3e570_row lin3e573_order lin3e653_find lin3e669_origin lin3e671_law lin3e697_bridge lin3e697_power lin3e697_mass lin3e92_crossz lin3h15_base lin3h15_e504_hist lin3h15_regular lin3h17_e546_gate lin3h17_e546_cut lin3h17_limit.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition startMassL (b:Line) ka := vL lam2 (kap2K ka) (@lin3h15_e504_hist.due b ka 0%nat).
Definition limitL (b:Line) ka Q := @lin3h17_e546_gate.rootLimit b ka Q.
Definition firstOverL (b:Line) k C := (forall q, (q<C)%nat -> limitL b k q) /\ ~limitL b k C.
Definition rootDateL (b:Line) k :=
 boundary_at (fun u=>(increase u*startMassL b k<=?limitMass k)%Z) (S (P0K k)).
Definition rootFirstL (b:Line) k C :=
 let d:=lowD k 3 in let x:=rowPrice d (@lin3h15_e504_hist.due b k 0%nat) C in
 tollL (dP d)<=x \/ ((C mod 2=1)%nat /\ AP (dP d)<x).
Definition rootFullL (b:Line) k C :=
 let d:=lowD k 3 in let r:=@lin3h15_e504_hist.due b k 0%nat in
 tollL (dP d)<=valueAt d r C (markerAt 2 C).
Definition rootEmptyL (b:Line) k C :=
 (C mod 2=0)%nat /\ valueAt (lowD k 3) (@lin3h15_e504_hist.due b k 0%nat) C (markerAt 2 C)<=AP (upperP k).
Definition rootCaseL (b:Line) k C := rootFirstL b k C \/ rootFullL b k C \/ rootEmptyL b k C.
Lemma initial_eqL b k : startMassL b k=vL lam2 (kap2K k) (@lin3h15_e504_hist.due b k 0%nat).
Proof.
 reflexivity.
Qed.
Theorem full_limitL b ka Q :
 limitL b ka Q <-> increase Q*startMassL b ka<=limitMass ka.
Proof.
 unfold limitL,lin3h17_e546_gate.rootLimit,increase,startMassL,limitMass. cbv zeta.
 set (m:=markerAt 2 Q).
 assert (H:(m<=Q)%nat) by (unfold m,markerAt;pose proof (Nat.Div0.mul_div_le (Q+1) 2);lia).
 replace (lam2^Z.of_nat Q) with (lam2^Z.of_nat m*lam2^Z.of_nat (Q-m)).
 2:{ rewrite <-Z.pow_add_r by lia. f_equal. lia. }
 generalize (vL lam2 (kap2K ka) (M2K ka)). generalize (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due b ka 0%nat)).
 intros t M.
 replace (muL lam2^Z.of_nat m*(lam2^Z.of_nat m*lam2^Z.of_nat (Q-m)*t))
    with (lam2^Z.of_nat m*(muL lam2^Z.of_nat m*lam2^Z.of_nat (Q-m)*t)) by ring.
 rewrite <-Z.mul_le_mono_pos_l by (apply Z.pow_pos_nonneg;unfold lam2;lia). reflexivity.
Qed.
Lemma start_regular ka : startMassL false ka=startMass ka.
Proof. unfold startMassL. rewrite due_regular. symmetry. apply initial_eq. Qed.
Definition seedFactor (b:Line) : Z := if b then 16336 else 1.
Lemma mass_scale b ka : (6<=ka)%nat -> startMass ka=seedFactor b*startMassL b ka.
Proof.
 intro K. destruct b.
 - rewrite initial_eq. exact (seed_scale ka K).
 - unfold seedFactor. rewrite Z.mul_1_l. symmetry. exact (start_regular ka).
Qed.
Lemma factor_range b : 1<=seedFactor b<=16336.
Proof. destruct b;unfold seedFactor;lia. Qed.
Lemma start_positive b ka : (6<=ka)%nat -> 0<startMassL b ka.
Proof.
 intro K. pose proof (proj1 (proj2 (proj2 (initial_ratio ka K)))) as P.
 rewrite (mass_scale b ka K) in P. pose proof (factor_range b). nia.
Qed.
Lemma line_limit b ka Q : (6<=ka)%nat -> lin3e546_gate.rootLimit ka Q -> limitL b ka Q.
Proof.
 intros K H. apply full_limit in H. apply full_limitL. rewrite (mass_scale b ka K) in H.
 pose proof (factor_range b) as F. pose proof (start_positive b ka K) as SP.
 assert (A:0<=increase Q).
 { unfold increase. cbv zeta. apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;unfold muL,lam2;lia. }
 revert H. generalize (limitMass ka). generalize (increase Q) A. generalize (startMassL b ka) SP.
 generalize (seedFactor b) F. clear. intros f F s SP i A M H.
 assert (T:0<=i*s) by (apply Z.mul_nonneg_nonneg;lia).
 replace (i*(f*s)) with (f*(i*s)) in H by ring. nia.
Qed.
Lemma increase_step Q : 0<=increase Q /\ lam2*increase Q<=increase (S Q).
Proof.
 assert (L:0<=lam2) by (unfold lam2;lia). assert (M:lam2<=muL lam2) by (unfold muL,lam2;lia).
 pose proof (Nat.div_mod Q 2 ltac:(lia)) as D. pose proof (Nat.mod_upper_bound Q 2 ltac:(lia)) as R.
 set (a:=(Q/2)%nat) in *.
 assert (P:0<=paired^Z.of_nat a) by (apply Z.pow_nonneg;unfold paired,muL,lam2;lia).
 destruct (Nat.eq_dec (Q mod 2) 0) as [E|E].
 - assert (X:Q=(2*a)%nat) by lia. rewrite X.
   destruct (paid_pair a) as [A B]. rewrite A,B. split;[exact P|]. nia.
 - assert (X:Q=S (2*a)) by lia. rewrite X.
   assert (Y:S (S (2*a))=(2*S a)%nat) by lia. rewrite Y.
   destruct (paid_pair a) as [_ B]. destruct (paid_pair (S a)) as [A _]. rewrite A,B.
   rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
   split;[apply Z.mul_nonneg_nonneg;[exact P|lia]|].
   replace (paired*paired^Z.of_nat a) with (lam2*(paired^Z.of_nat a*muL lam2)) by (unfold paired;ring). lia.
Qed.
Lemma regular_limit b ka Q : (6<=ka)%nat -> limitL b ka (S Q) -> lin3e546_gate.rootLimit ka Q.
Proof.
 intros K H. apply full_limitL in H. apply full_limit. rewrite (mass_scale b ka K).
 pose proof (factor_range b) as F. pose proof (start_positive b ka K) as SP.
 destruct (increase_step Q) as [A B].
 revert H. generalize (limitMass ka). revert B. generalize (increase (S Q)). revert A. generalize (increase Q).
 revert SP. generalize (startMassL b ka). revert F. generalize (seedFactor b). unfold lam2. clear.
 intros f F s SP i A j B M H.
 assert (T:0<=i*s) by (apply Z.mul_nonneg_nonneg;lia).
 assert (U:68317413376*i*s<=j*s) by (apply Z.mul_le_mono_nonneg_r;lia).
 replace (i*(f*s)) with (f*(i*s)) by ring. nia.
Qed.
Lemma at_cutL b k C q : (6<=k)%nat -> firstOverL b k C -> (limitL b k q <-> (q<C)%nat).
Proof.
 intros K [A B]. split.
 - intro H. apply Nat.nle_gt. intro L. exact (B (@prior_limit b k C q K L H)).
 - exact (A q).
Qed.
Theorem root_dateL b k : (7<=k)%nat -> firstOverL b k (rootDateL b k).
Proof.
 intro K.
 destruct (boundary_spec (fun u=>(increase u*startMassL b k<=?limitMass k)%Z) (S (P0K k)))
   as (_ & J & H). fold (rootDateL b k) in J,H. split.
 - intros i I. exact (proj2 (full_limitL b k i) (proj1 (Z.leb_le _ _) (H i I))).
 - destruct J as [J|J].
   + rewrite J. intro L. apply regular_limit in L;[|lia]. revert L.
     pose proof (pK_big k ltac:(lia)) as G.
     apply late_date;[lia|unfold pK in G;lia|unfold slow;fold (pK k);lia].
   + apply Z.leb_gt in J. intro L. apply full_limitL in L. lia.
Qed.
Lemma root_uniqueL b k C D : (6<=k)%nat -> firstOverL b k C -> firstOverL b k D -> C=D.
Proof.
 intros K X Y. destruct (lt_eq_lt_dec C D) as [[L|E]|L];[|exact E|].
 - exact (False_rect _ (proj2 X (proj1 Y C L))).
 - exact (False_rect _ (proj2 Y (proj1 X D L))).
Qed.
Lemma root_pinL b k C : (7<=k)%nat -> limitL b k C -> ~limitL b k (S C) -> rootDateL b k=S C.
Proof.
 intros K A B. pose proof (root_dateL b k K) as F.
 pose proof (proj1 (at_cutL b k _ C ltac:(lia) F) A).
 assert (~(S C<rootDateL b k)%nat) by (intro W;exact (B (proj2 (at_cutL b k _ (S C) ltac:(lia) F) W))).
 lia.
Qed.
Theorem date_window b k : (7<=k)%nat -> (rootDate k<=rootDateL b k<=S (rootDate k))%nat.
Proof.
 intro K. pose proof (root_date k K) as [A B]. pose proof (root_dateL b k K) as F. split.
 - apply Nat.nlt_ge. intro L.
   exact (proj2 F (line_limit b k _ ltac:(lia) (A _ L))).
 - apply Nat.nlt_ge. intro L.
   exact (B (regular_limit b k _ ltac:(lia) (proj1 F _ L))).
Qed.
Lemma full_afterL b k C :
 (7<=k)%nat -> vL lam2 (kap2K k) (tollL (upperP k))<=increase C*startMassL b k ->
 rootFullL b k C /\ ~limitL b k C.
Proof.
 intros K E. destruct (bottom_ready k K) as [V R].
 pose proof (specialize_mass k (k+5) (c2K k) (kap2K k) (lo2K k) (M2K k) false
   (k+5) (D02K k) (k+5) (k+6) 3 (@lin3h15_e504_hist.due b k 0%nat) C (proj1 V) R) as Q.
 rewrite initial_eqL in E. specialize (Q E). destruct Q as [T U].
 split;[exact T|]. intro P. apply U.
 apply (proj1 (full_limitL b k C)) in P. rewrite initial_eqL,final_eq in P. exact P.
Qed.
Lemma toll_cost k :
 (7<=k)%nat -> 3*vL lam2 (kap2K k) (tollL (upperP k))<=(32*lam2-29)*root_power k.
Proof.
 intro K. assert (K6:(6<=k)%nat) by lia.
 assert (B:kap2K k<=root_power k).
 { destruct (initial_ratio k K6) as (P & _ & T & _).
   pose proof (proj2 (ceiling_bounds k K6)) as C.
   pose proof (proj1 (full_limit k 1) (safe_small k 1 K6 ltac:(lia))) as X.
   change (273269653501*startMass k<=limitMass k) in X.
   assert (Y:kap2K k<=startMass k).
   { rewrite initial_eq. unfold vL,lam2. pose proof (proj1 (lin3e504_band.due_band k 0 K6 ltac:(lia))).
     unfold lo2K in *. lia. }
   cbv zeta in P. change (2^36) with 68719476736 in C. lia. }
 pose proof (regPL k 1 ltac:(lia)) as H. change (RegSz (upperP k)) in H.
 unfold vL,tollL. rewrite (UK_R _ H).
 pose proof (L_A _ H). unfold lam2,root_power in *. lia.
Qed.
