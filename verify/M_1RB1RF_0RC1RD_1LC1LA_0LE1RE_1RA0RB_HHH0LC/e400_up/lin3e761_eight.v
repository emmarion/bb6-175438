From L3 Require lin3e395_band lin3e584_plan lin3e742_level lin3e743_room lin3e761_width lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e584_plan lin3e395_band lin3e742_level lin3e743_room lin3e761_width lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e72_ind.seqL lin3e56_memo.lp altitude p4.
Theorem width_seven fb :
 (initial_width 4 fb<=p4 (altitude 8 2-7))%Z.
Proof.
 rewrite p4_eq. refine (Z.le_trans _ _ _ (odd_width 4 fb eq_refl) _).
 apply Z.pow_le_mono_r;[lia|]. rewrite eighth_top. pose proof (proj2 next_prices). lia.
Qed.
