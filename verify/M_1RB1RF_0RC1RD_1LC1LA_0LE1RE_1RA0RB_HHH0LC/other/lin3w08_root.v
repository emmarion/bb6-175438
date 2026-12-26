From L3 Require lin3e223_place lin3e224_class lin3e227_upper lin3e27_geo lin3e309_factors lin3e38_k2 lin3e547_amount lin3e547_product lin3e697_power lin3e83_law lin3e92_inv lin3h17_e546_cut lin3h17_e546_gate lin3h68_nine lin3h68_root lin3h92_meter lin3i04_start lin3w08_pow lin3w08_start lin3w08_turn.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e38_k2 lin3e83_law lin3e223_place lin3e227_upper lin3e309_factors lin3e547_product lin3e697_power lin3h17_e546_gate lin3h17_e546_cut lin3e547_amount lin3h68_root.
Local Open Scope Z_scope.
Local Opaque lin3e671_law.rootDate Z.pow.
Local Opaque startMass limitMass.
Lemma line_start ka : (6<=ka)%nat ->
 startMassL true ka=lin3e224_class.magnify ka*(17*(5*Bq ka-1))*Yq ka 17 4.
Proof.
 intro K. pose proof (mass_scale true ka K) as M. unfold seedFactor in M.
 rewrite (lin3i04_start.start_form ka K) in M.
 assert (Y:Yq ka 20 5=16336*Yq ka 17 4).
 { unfold Yq. rewrite !p2_pow. change (Z.of_nat (5-2)) with 3. change (Z.of_nat (4-2)) with 2.
   change (4*Z.of_nat 20-6-8*3) with 50. change (4*Z.of_nat 17-6-8*2) with 46.
   change (1021^3) with (1021*1021^2). change (2^50) with (16*2^46). ring. }
 rewrite Y in M. revert M. generalize (startMassL true ka),(lin3e224_class.magnify ka*(17*(5*Bq ka-1))),(Yq ka 17 4).
 clear. intros. nia.
Qed.
Lemma twice_next a : (2*S a=S (S (2*a)))%nat.
Proof. lia. Qed.
Theorem line_sharp k Q :
 (7<=k)%nat -> 64<=pK k -> 0<Yq k 17 4 ->
 increase Q*Yq k 17 4*lin3i04_start.N1<=lin3i04_start.N2*base_power k -> limitL true k Q.
Proof.
 intros K P64 Y L. assert (K6:(6<=k)%nat) by lia.
 apply full_limitL. rewrite (line_start k K6).
 apply lin3w08_start.sharp_seed;[exact K6|exact P64|exact (proj1 (increase_step Q))|exact Y|exact L].
Qed.
Theorem line_toll k a :
 (7<=k)%nat ->
 (32*lam2-29)*16336*base_power k<=paired^Z.of_nat (S a)*(3*(2^105*Yq k 20 5)) ->
 rootFullL true k (S (S (2*a))) /\ ~limitL true k (S (S (2*a))) /\ rootFirstL true k (S (S (2*a))).
Proof.
 intros K T. assert (K6:(6<=k)%nat) by lia.
 assert (Pp:0<=paired) by (vm_compute;discriminate).
 destruct (paid_pair (S a)) as [B _]. rewrite (twice_next a) in B.
 assert (Tl:vL lam2 (kap2K k) (tollL (upperP k))<=increase (S (S (2*a)))*startMassL true k).
 { apply (lin3h68_nine.toll_squeeze k _ (2^105*Yq k 20 5) K).
   - rewrite B. apply Z.pow_nonneg. exact Pp.
   - apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;lia|].
     apply Z.lt_le_incl. apply lin3e92_inv.Yq_pos;unfold lin3e92_inv.expOK;lia.
   - exact (proj1 (sizeStart k K6)).
   - rewrite B. exact T. }
 destruct (full_afterL true k _ K Tl) as [F N]. split;[exact F|]. split;[exact N|].
 exact (lin3h68_nine.full_first true k _ (lin3h68_nine.even_form a) F).
Qed.
Theorem line_root k a :
 (7<=k)%nat -> 64<=pK k -> 0<Yq k 17 4 ->
 increase (S (2*a))*Yq k 17 4*lin3i04_start.N1<=lin3i04_start.N2*base_power k ->
 (32*lam2-29)*16336*base_power k<=paired^Z.of_nat (S a)*(3*(2^105*Yq k 20 5)) ->
 firstOverL true k (S (S (2*a))) /\ rootFirstL true k (S (S (2*a))) /\ rootDateL true k=S (S (2*a)).
Proof.
 intros K P64 Y L T. pose proof (line_sharp k _ K P64 Y L) as Lim.
 destruct (line_toll k a K T) as (_ & N & G).
 pose proof (root_pinL true k _ K Lim N) as D.
 pose proof (root_dateL true k K) as O. rewrite D in O. exact (conj O (conj G D)).
Qed.
Definition m17 : nat := (4096*(4096*53+234)+931)%nat.
Lemma m17_val : Z.of_nat m17=890151843.
Proof. unfold m17. lia. Qed.
Lemma paired_pos : 0<=paired. Proof. vm_compute. discriminate. Qed.
Lemma paired_up : lin3w08_pow.UB paired (lin3w08_pow.upN (paired,0)).
Proof. apply lin3w08_pow.UB_const. exact paired_pos. Qed.
Lemma paired_dn : lin3w08_pow.LB paired (lin3w08_pow.dnN (paired,0)).
Proof. apply lin3w08_pow.LB_const. exact paired_pos. Qed.
Lemma limit_number17 :
 paired^1780303692*(55916575504654373208510050674409472*lin3i04_start.N1)<=lin3i04_start.N2*2^131712330407.
Proof.
 apply (lin3w08_pow.le_bounds _ _
   (lin3w08_pow.mulU (lin3w08_pow.powU (lin3w08_pow.upN (paired,0)) 1780303692)
     (lin3w08_pow.upN (55916575504654373208510050674409472*lin3i04_start.N1,0)))
   (lin3w08_pow.mulD (lin3w08_pow.dnN (lin3i04_start.N2,0)) (1,131712330407))).
 - apply lin3w08_pow.mulU_ok;[apply Z.pow_nonneg;exact paired_pos|vm_compute;discriminate| |].
   + apply lin3w08_pow.powU_ok;[exact paired_pos|exact paired_up].
   + apply lin3w08_pow.UB_const. vm_compute. discriminate.
 - apply lin3w08_pow.mulD_ok;[apply lin3w08_pow.LB_const|apply lin3w08_pow.LB_two];vm_compute;discriminate.
 - vm_compute. reflexivity.
Qed.
Lemma even_date m : (2*(2*m+6)=4*m+12)%nat.
Proof. lia. Qed.
Lemma half17 : Z.of_nat (2*m17+6)=1780303692.
Proof. pose proof m17_val. lia. Qed.
Theorem safe17 : limitL true 17 (4*m17+12).
Proof.
 rewrite <-(even_date m17). apply line_sharp.
 - repeat constructor.
 - rewrite lin3w08_turn.scale17. discriminate.
 - exact lin3w08_turn.y17_pos.
 - rewrite (proj1 (paid_pair (2*m17+6))),half17,lin3w08_turn.y17_val. unfold base_power. rewrite lin3w08_turn.scale17.
   refine (Z.le_trans _ _ _ (Z.eq_le_incl _ _ _) limit_number17). rewrite <-!Z.mul_assoc. reflexivity.
Qed.
Theorem limit17 Q : (Q<=4*m17+12)%nat -> @lin3h17_e546_gate.rootLimit true 17 Q.
Proof. intro H. exact (@prior_limit true 17 Q (4*m17+12) ltac:(repeat constructor) H safe17). Qed.
Lemma late17 : (4*m17+14<lin3h92_meter.lastTurnL 17)%nat.
Proof.
 rewrite lin3w08_turn.last17. pose proof m17_val. pose proof lin3w08_turn.q17_val. lia.
Qed.
