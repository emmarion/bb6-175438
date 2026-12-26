From L3 Require lin3e243_affine lin3e243_place lin3e243_range lin3e244_cap lin3e244_loop lin3e38_up.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up.
Import ListNotations.
From L3 Require Import lin3e243_place lin3e243_affine lin3e243_range lin3e244_cap lin3e244_loop.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma seed3 ka r h y : 2<=h -> series3 ka r h ->
 let st:=post3 ka (shift3 ka 1 r) y in
 pre3 ka st -> waiting st /\ length (rsOf st)=1 /\ aligned3 ka (shift3 ka 2 r) st.
Proof.
 intros D F st H. split;[exact I|]. split;[reflexivity|].
 exact (align3 ka (shift3 ka 1 r) st (F 2 D) H eq_refl).
Qed.
Definition both3 ka r y := twoZones ka r 2 (post3 ka (shift3 ka 1 r) y).
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK lin3e228_loop.Loop lin3e228_free.Aligned lin3e227_relay.balanceAt lin3e229_test.passesU lin3e230_fire.third lin3e236_push.after3 lin3e236_fresh.freshL lin3e236_turns.ready4 lin3e238_guard.allows3 lin3e237_amount.budget3 lin3e237_affine.synced lin3e237_amount.balance3 lin3e238_cross.even4 lin3e221_start.count5 lin3e241_size.odd4 pre3 post3 lin3e243_cycle.ThirdLoop lin3e244_move.advance3 twoZones.
