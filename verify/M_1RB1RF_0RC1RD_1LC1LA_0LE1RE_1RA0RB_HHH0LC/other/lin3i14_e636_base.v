From L3 Require lin3e221_loop lin3e550_first lin3e617_path lin3e623_detail lin3e627_pending lin3e636_base lin3i14_e634_loop lin3i14_e636_ports lin3i14_e636_short.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop lin3e617_path.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e550_first.
Local Open Scope nat_scope.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows lin3e628_ratio.stableSize.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e615_edit.paidRows lin3e631_shape.evenReady.
From L3 Require Import lin3i14_e634_loop lin3e623_detail lin3e627_pending.
Local Open Scope nat_scope.
Local Opaque clockAt lin3e629_hit.digitAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall lin3e570_row.rowIn lin3e634_pass.marked lin3e634_seed.next_input lin3e635_stream.beside lin3e570_lift.emptySlots.
From L3 Require Import lin3i14_e636_short lin3i14_e636_ports lin3e221_loop lin3e550_first lin3e617_path lin3e636_base.
Local Open Scope nat_scope.
Theorem clock_visits n D P g m x :
 let k:=level n in
 7<=k -> firstPrice k x -> clockAt D m<=x -> due D m ->
 visits n (S (length D)) (visitDate D) P g m (clockState n D P g).
Proof.
 intros k K X L B.
 assert (U:forall i,i<=m -> clockAt D i<=x) by
   (intros i H;exact (Nat.le_trans _ _ _ (earlier_clock _ _ _ H) L)).
 split.
 - intros R j t c q a p w F G H T. exact (clock_flat _ _ _ _ _ _ _ _ _ _ _ _ _ _ K X
    (U _ F) G H (paid_prefix D _ m F B) T).
 - split.
   + intros R j t c w C h s p q F G M E H T.
     exact (inner_request n D P g j t w s p R C h c x K X (U _ F) (paid_prefix D _ m F B) G M E H T).
   + split.
     * intros R j t c w C y u s p q F M E H T.
       exact (occupied_pending n D P g j t w s p R C y u c x K X (U _ F) (paid_prefix D _ m F B) M E H T).
     * intros R j t c F H. exact (pending_visit _ _ _ _ _ _ _ _ _ _ K X (U _ F) H (paid_prefix D _ m F B)).
Qed.
