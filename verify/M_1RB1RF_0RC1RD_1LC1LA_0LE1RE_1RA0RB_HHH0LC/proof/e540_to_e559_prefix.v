(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e39_to_e311_floor e206_to_e618_low e237_to_xx0_contact e27_to_e38_up e311_to_e525_entry e39_to_w48_pow e516_to_e581_gate.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e552_max.
Import lin3e41_tow lin3e525_tick lin3e34_tr.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma last_bounded f rs r :
 budgeted f r rs -> last (newL (dP f) r rs) 0<=dM f.
Proof. intros (_ & T). exact (proj2 (lin3e525_pass.tested_last T)). Qed.
End lin3e552_max.

Module lin3e569_track.
Import lin3e530_ledger lin3e34_tr lin3e544_head.
Local Open Scope Z_scope. Local Open Scope nat_scope.
(* At visit h exactly floor(h/2) markers have been written. The parity
   of h tells us whether the first slot is already occupied. *)
Definition spare (a:option N) := match a with None=>1 | Some _=>0 end.
Definition onLedger P l c r h z :=
 let rs:=ledger l c r h (h/2) in
 solid P rs /\ exists G a b t, z=lvOf P (rs,G,a,b)::t /\ 2*(h/2)+spare a=h.
Lemma drop_solid P r rs :
 solid P (newL P r rs) -> solid P (removelast (newL P r rs)).
Proof.
 generalize (newL P r rs). intros [|a t] H;[constructor|].
 unfold solid in *. assert (J:a::t<>[]) by discriminate. rewrite (app_removelast_last 0%Z J) in H.
 apply Forall_app in H. exact (proj1 H).
Qed.
End lin3e569_track.

Module lin3e540_entry.
Import lin3e366_join lin3e371_drain lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque p4.
Definition firstHeight ka := throughD ka (depthD ka).
End lin3e540_entry.
