From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e38_k2.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e93_sweep lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e39_inst lin3e20_zone lin3e9_inv lin3e27_geo lin3h15_e504_hist lin3h20_admt lin3e516_digit lin3e38_lvl lin3e42_fast lin3h32_line.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3e581_range lin3e267_class lin3e267_law lin3e270_range lin3h40_row.
From Coq Require Import Znumtheory.
Local Open Scope Z_scope.
Local Transparent lamT.
Lemma lam_four i : (4 | lamT i).
Proof.
 induction i as [|i IH].
 - exists 17079353344. reflexivity.
 - cbn [lamT]. destruct IH as [q E]. rewrite E. unfold lamNext. exists (q*muL (q*4)*(q*4*muL (q*4))). rewrite Z.pow_2_r. generalize (muL (q*4)). intro m. ring.
Qed.
Local Opaque lamT.
Lemma tower_coprime i : rel_prime 4 (15*(lamT i-1)).
Proof.
 destruct (lam_four i) as [q E]. rewrite E.
 apply bezout_rel_prime. apply (Bezout_intro _ _ _ (4-15*q) 1). ring.
Qed.
Theorem upper_class ka i cl h0 kc jc kk j W c v :
 (3<=ka)%nat -> (2*S j<=PbK ka)%nat -> (mZ j | 15*W) ->
 massG (lin3e267_class.descriptor ka i cl h0 kc jc kk) W c v -> v mod mZ j=residue ka j i.
Proof.
 intros K J DW M.
 assert (HR:(kapT ka (S i)+(lamT (S i)-1)*residue ka j i) mod mZ j=0).
 { unfold residue. apply lin3e39_inst.res_modc;[apply mZ_pos|]. exact (lin3e39_inst.res_tower ka j (S i) K J). }
 pose proof (lin3e516_digit.class_divides j _ _ (residue ka j i) v HR (tower_coprime (S i))) as CD.
 assert (E:residue ka j i mod mZ j=residue ka j i) by (unfold residue;apply Z.mod_mod;pose proof (mZ_pos j);lia).
 rewrite E in CD. apply (proj2 CD). unfold massG in M. cbn [dlam dkap lin3e267_class.descriptor] in M. rewrite M.
 destruct DW as [q Q]. exists (c*q). replace (15*(c*W)) with (c*(15*W)) by ring. rewrite Q. ring.
Qed.
Lemma upper_widths ka i : (6<=ka)%nat -> (i<=100)%nat ->
 (2*S (childH ka i)<=PbK ka)%nat /\ (childH ka i<=PL ka 2)%nat.
Proof.
 intros K I. pose proof (lin3e35_kap.LpN_lin (ka-1)) as L.
 unfold childH,span,PbK. cbn [PL]. unfold Pnx,PK,P0K,lK. lia.
Qed.
Theorem aligned_row ka i cl h0 kc jc kk W x U :
 let e:=lin3e267_class.descriptor ka i cl h0 kc jc kk in
 (6<=ka)%nat -> (2<=i<=100)%nat -> (mZ (childH ka i) | 15*W) ->
 LvD e -> RegA (dP e) -> (4<=dP e)%nat -> 4<=dlam e -> 0<=W ->
 (forall u, (u<=U)%nat -> massG e W (dlam e^Z.of_nat u) (x u)) ->
 (forall u k v, (k<=u)%nat -> (u+k<=U)%nat -> massG e W (cfL (dlam e) u k) v -> okG e v) ->
 rowRoute e W x U.
Proof.
 intros e K I DW HD HR H4 Hl HW Hin Htest.
 destruct (upper_widths ka i K ltac:(lia)) as (W1 & W2).
 apply (upper_row ka i e W x U K ltac:(lia) W1 W2 eq_refl HD HR H4 Hl HW Hin Htest).
 intros u k v M. exact (upper_class ka i cl h0 kc jc kk _ W _ v ltac:(lia) W1 DW M).
Qed.
Lemma seed_aligned ka j m A : (6<=ka)%nat -> (S j<=23+m)%nat -> (4^Z.of_nat m | A) ->
 (mZ j | 15*(A*vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0))).
Proof.
 intros K J [a Ea]. destruct (lin3h20_admt.origin_digit ka K) as [q Q]. rewrite p4_eq in Q.
 revert Q. generalize (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)). intros s Q.
 replace (15*(A*s)) with (A*(15*s)) by ring. rewrite Q,Ea.
 unfold mZ. change (Z.of_nat 23) with 23. exists (a*q*4^Z.of_nat (23+m-S j)).
 replace (a*q*4^Z.of_nat (23+m-S j)*4^Z.of_nat (S j)) with (a*q*(4^Z.of_nat (23+m-S j)*4^Z.of_nat (S j))) by ring.
 rewrite <-Z.pow_add_r by lia. replace (Z.of_nat (23+m-S j)+Z.of_nat (S j)) with (Z.of_nat m+23) by lia.
 rewrite Z.pow_add_r by lia. ring.
Qed.
