From L3 Require lin3e20_zone lin3e223_place lin3e41_fin lin3e525_tick lin3e560_gap lin3h22_blank lin3h30_restart.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e223_place lin3e560_gap lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e41_fin lin3e525_tick lin3h22_blank lin3h30_restart.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Lemma after_ready ka p tok : 3<=ka -> 2*Pnx (upperP ka)+5<=p -> lin3e560_gap.strongPrice p tok ->
 lin3e525_tick.readyGap (lin3e41_fin.d3K ka 0 0 0) (rowTwoAfter ka (N.of_nat tok)).
Proof.
 intros K HP Pr. unfold rowTwoAfter. replace (N.of_nat tok-2)%N with (N.of_nat (tok-2)) by lia.
 exact (fresh_ready ka p tok K HP Pr).
Qed.
