From L3 Require lin3e105_skel lin3e111_marg lin3e20_zone lin3e27_merge lin3e38_sz lin3e42_fast lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e722_cap lin3e722_gap lin3e722_place lin3e722_price lin3e727_six lin3e734_scale lin3e735_full lin3e93_sweep lin3e9_unit.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e20_zone lin3e38_sz lin3e42_fast lin3e105_skel lin3e111_marg lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
From L3 Require Import lin3e722_place lin3e727_six lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 BQ lin3e107_sweep.vfrzX vmk vend.
From L3 Require Import lin3e734_scale lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e131_foldw.vfrzW lin3e131_foldw.frz1F.
From L3 Require Import lin3e27_merge lin3e38_sz lin3e722_cap lin3e722_gap lin3e722_price lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque p4 vtrain BQ.
From L3 Require Import lin3e735_full lin3e93_sweep.
Local Open Scope Z_scope.
Definition middleFee P x := Z.to_N ((128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true).
Lemma middle_price P x :
 RegA P -> (P mod 4=0)%nat -> earlyPrice P x -> priceA P (middleFee P x).
Proof.
 intros R D [B [U M]]. pose proof (proj1 R) as H.
 pose proof (og_full P R) as O. pose proof (og_digit P R D) as T.
 pose proof (paid_space P ltac:(pose proof (proj1 H);lia)) as C.
 pose proof (A_big _ H) as L. rewrite p4_eq in C. unfold priceA,middleFee.
 set (A:=4^Z.of_nat P) in *.
 assert (E:0<=A*x /\ 4*(A*x)<=A*A) by nia.
 assert (J:A<=(128*A+1)*x+OGc (S P) (KR P) true<=p4 (Pnx P)) by nia.
 split.
 - rewrite Z2N.id by lia. rewrite p4_eq. exact J.
 - apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod,Z2N.id by lia.
   change (Z.of_N 4) with 4. replace ((128*A+1)*x) with (128*(A*x)+x) by ring. lia.
Qed.
Local Open Scope nat_scope.
Lemma next_marker r P q s g :
 fullRoom r P q -> priceA P g -> funding r true P q 3 s ->
 exists a,vmk s g=Some a /\ margin (r+1) (p4 (Pnx P)) K1 0 (S q) 1 a.
Proof.
 intros (D & L & W & U) ([A B] & T) H.
 assert (J:upRoom r P (q-P-1)).
 { split;[exact D|]. split;[exact L|]. split;lia. }
 pose proof (lift_price _ _ _ J) as Cost. replace (q-P-1+P+1) with q in Cost by lia.
 pose proof (big_price P L) as F. pose proof (small_cost P q L U) as G.
 pose proof (lift_reserve r (p4 P) (p4 (Pnx P)) K1 0 q 3 s (proj1 D)
   ltac:(lia) ltac:(lia) Cost H) as Next.
 destruct (bank_marker (r+1) (p4 (Pnx P)) K1 0 q 3 s g ltac:(lia) ltac:(lia)
   ltac:(lia) ltac:(lia) ltac:(discriminate) Next ltac:(change (BQ q<=Z.of_N g)%Z;lia) ltac:(lia)) as (a & E & V).
 rewrite T in V. exact (ex_intro _ a (conj E V)).
Qed.
