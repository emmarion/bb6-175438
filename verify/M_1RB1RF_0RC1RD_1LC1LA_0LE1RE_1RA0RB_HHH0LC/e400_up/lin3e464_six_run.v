From L3 Require lin3e257_measured lin3e346_reset lin3e41_tow lin3e420_clock lin3e439_six_run lin3e440_bill lin3e444_six lin3e461_rows lin3e464_margin lin3e464_six.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e257_measured lin3e420_clock.
Import ListNotations.
From L3 Require Import lin3e346_reset lin3e461_rows lin3e464_margin lin3e440_bill lin3e444_six.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e374_dates.remB lin3e283_scheme.rows_at lin3e316_turn.changed lin3e317_one.carry_top lin3e390_depth.outputB.
From L3 Require Import lin3e464_six.
Theorem margin800 : Reserve (dP (lowD 6 3)) (reset800 2).
Proof.
 destruct lin3e439_six_run.blank_6756 as (_ & _ & _ & l & R & v & u & src & dst &
    Offer & Train & Gap & Run & Start & Fail & Path & End & es & low & st & ts & last &
    E & L & Rows & Size & Rest & Move & Next).
 exact (reserve_turn 2 false l _ 3 24 fourMode 796 _ last ltac:(lia) res6 eq_refl feed796 due799 Next).
Qed.
