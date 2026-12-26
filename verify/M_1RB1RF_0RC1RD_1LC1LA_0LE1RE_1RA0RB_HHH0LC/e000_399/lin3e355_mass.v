From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e38_l1c lin3e213_pair lin3e220_merge lin3e212_merge lin3e212_short lin3e212_place lin3e212_edge lin3e115_entry lin3e89_pop lin3e89_climb lin3e92_inv lin3e221_partial lin3e190_merge.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition correction ka a :=
 remT ka (i6K ka a) 2-roomK ka a-bA15 ka a/15.
Lemma start_total ka a v rho k : (3<=ka)%nat -> shortfall ka a v rho k ->
 Z.of_nat (massStart ka a v)=Z.of_nat v+correction ka a+
 14*Z.of_nat (PK ka)+37.
Proof.
 intros K S0.
 pose proof (proj1 (proj2 (proj2 (proj2 S0)))) as A.
 assert (V:Z.of_N (avail ka a v)=Z.of_nat v-6-roomK ka a-C0K ka a).
 { unfold avail,tailgap in *. clear - A. lia. }
 assert (P:(0<massStart ka a v)%nat).
 { rewrite <- (mass_exact _ _ _ _ _ S0). unfold total, mass. lia. }
 pose proof (OGPE_K ka K) as E.
 unfold correction,massStart,gainM,lin3e212_edge.margin,lin3e212_merge.debit,family in P |- *.
 rewrite Z2Nat.id by lia. unfold C0K in V. clear - E V. lia.
Qed.
