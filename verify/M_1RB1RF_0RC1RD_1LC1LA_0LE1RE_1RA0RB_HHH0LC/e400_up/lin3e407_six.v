From BusyCoq Require Individual62.
From L3 Require lin3e358_buffer lin3e358_entry lin3e359_scale lin3e359_six lin3e362_gate lin3e363_gap lin3e363_guard lin3e364_test lin3e366_join lin3e367_guards lin3e370_both lin3e395_entry lin3e406_one_run lin3e407_relay lin3e407_stack lin3e91_chain lin3e96_ind.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e366_join lin3e364_test lin3e359_scale lin3e367_guards lin3e359_six lin3e363_guard lin3e363_gap lin3e362_gate lin3e91_chain lin3e96_ind lin3e370_both lin3e407_stack lin3e407_relay lin3e395_entry lin3e358_entry lin3e358_buffer.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e203_ret.power lin3e93_sweep.p4 lin3e137_cnt.cntA lin3e35_kap.P0K lin3e35_kap.PK.
Theorem first_tag_six :
 firstRelay_tag 2 (Fb1R 3) (farS (FarO (N.to_nat 16411559))) (3*reserve6)%Z (ceiling6,1%Z) c0.
Proof.
 apply (regular_relay_tag 2 _ _ _ _ _ 1 9 10 11 0).
 - exact (conj (le_n 5) (conj eq_refl (conj fits_fourteen (conj (le_n 9)
    (conj gates_six (conj permit_six (conj exceeds_six (conj window_six
      (conj tokens_ten enable_twelve))))))))).
 - exact (reserve_D _ _ 16411559 scale_six depth_six ltac:(discriminate)).
 - exact (proj1 early_conditions).
 - exact (proj2 early_conditions).
 - destruct lin3e406_one_run.entry_one as (gd & Run & Room & Max).
   apply regular_stack_law_tag;[lia|exact power_six|].
   apply regular_four_more_tag;[lia|].
   exact (regular_parent_tag 3 (Fb1R 3) gd (farS (FarO (N.to_nat 16411559)))
    (3*reserve6)%Z (ceiling6,1%Z) c0 (nonnegative_scale (N.to_nat 16411559-16)) Room Max Run).
Qed.
