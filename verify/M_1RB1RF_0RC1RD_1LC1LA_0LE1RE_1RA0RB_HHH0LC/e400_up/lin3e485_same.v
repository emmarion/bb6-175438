From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap lin3e36_res.
Import ListNotations.
From L3 Require Import lin3e196_born lin3e354_birth lin3e360_head lin3e89_climb lin3e89_pop lin3e483_uniform lin3e92_inv lin3e480_early lin3e484_both lin3e362_count.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition gap_at_six ka := Z.to_nat (remT ka 6 2).
Definition start_count ka := independent (PK ka) (gap_at_six ka).
Lemma regular_gap ka a c :
 6<=ka -> i0K ka+a=6 -> birth_cost (P0K ka) c ->
 creditA ka 4 a c=remT ka 6 2.
Proof.
 intros K E C. pose proof (proj1 (fits_open ka K)) as J.
 pose proof (fee_rem ka 4 K J) as L.
 replace (4+2) with (i0K ka+a) in L by lia.
 change (15*remT ka (i0K ka+a) 2=15*(amount ka 4-2-roomK ka a)-bA15 ka a)%Z in L.
 rewrite (proj1 (pre_amount ka 4 ltac:(lia) J)) in L.
 unfold early_amount in L. rewrite <-(birth_round (P0K ka) c ltac:(unfold P0K;lia) C) in L.
 unfold creditA. rewrite <-E. lia.
Qed.
