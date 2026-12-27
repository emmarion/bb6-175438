From L3 Require Import e116_to_e208_marker e126_to_e402_gate e12_to_e17_bval e197_to_e213_contact e208_to_e371_end e213_to_e220_choice e84_to_zq_form
 e93_to_e612_life.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e35_kap lin3e36_res lin3e213_train lin3e93_sweep.
Import lin3e35_kap lin3e36_res lin3e17_any lin3e136_gap lin3e205_four lin3e208_marker lin3e116_abs lin3e203_ret lin3e209_supply lin3e209_drop
 lin3e212_bill lin3e213_train lin3e214_end lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma mark_bound p I :
 (I<=p4 (S (2*p+3)))%Z ->
 (markV p I <= 8*p4 (tsize p))%Z.
Proof.
 intro H.
 assert (E: (p4 (tsize p)=64*p4 (S p)*p4 (S (2*p+3)))%Z).
 { unfold tsize. rewrite p4plus,p4plus. change (p4 3) with 64%Z. ring. }
 pose proof (four_pos (S p)) as A. pose proof (four_pos (S (2*p+3))) as B.
 pose proof (four_pos (S (S p))) as C.
 pose proof (trv_formula (S p) (I1of (shift0 I) p)) as T.
 assert (L:(I1of (shift0 I) p+2<=8*p4 (S (2*p+3)))%Z).
 { unfold I1of,shift0. rewrite <-p4_eq.
   assert (K:(16<=p4 (S (2*p+3)))%Z).
   { change 16%Z with (p4 2). rewrite !p4_eq. apply Z.pow_le_mono_r;lia. }
   destruct (Nat.even (bres I));lia. }
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 (S p)) ltac:(lia) L).
 unfold markV. rewrite E. rewrite fourS in A. pose proof (four_pos p).
 revert T H0. generalize (trv (S p) (I1of (shift0 I) p)) (I1of (shift0 I) p) (p4 (S (2*p+3))).
 assert (J:(4<=p4 (S p))%Z) by (rewrite fourS;lia).
 revert J. generalize (p4 (S p)). clear. intros. nia.
Qed.
Lemma leftover q I g : 1<=q -> (I<=8*p4 q)%Z ->
 (power q<=Z.of_nat g)%Z -> (p4 q<=Z.of_nat (remains q I g))%Z.
Proof.
 intros Q U H. pose proof (p4_Lp (q-1)) as T.
 replace (S (q-1)) with q in T by lia.
 unfold power in H. rewrite <-p4_eq in H.
 replace (q+3) with (S (S (S q))) in H by lia. rewrite !fourS in H.
 unfold remains,gdead. rewrite fourS. lia.
Qed.
Lemma rear_bound ka i x y u c :
 3<=ka -> S (S (S i))<=i0K ka ->
 (4*power (tsize (P0K ka))<=Z.of_nat y)%Z ->
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka)))%Z ->
 (p4 (tsize (P0K ka)) <= Z.of_nat (afterV ka i x y u c))%Z.
Proof.
 intros K J Y U. destruct (start4 ka i K ltac:(lia)) as (_ & _ & (A & _) & _).
 pose proof (supply ka i x y K A Y) as S1.
 destruct (metered ka _ u K J U) as (e & X & n & _ & _ & L & E & _).
 pose proof (Ew_ub X) as T. rewrite L,E,<-p4_eq in T.
 unfold afterV. cbv zeta. apply leftover; [unfold tsize;lia|apply mark_bound;lia|lia].
Qed.
