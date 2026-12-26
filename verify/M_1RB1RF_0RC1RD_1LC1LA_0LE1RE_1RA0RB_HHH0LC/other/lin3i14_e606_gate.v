From BusyCoq Require TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e358_entry lin3e476_step lin3i14_e476_step lin3e502_close lin3e96_ind lin3e91_chain lin3e221_loop lin3i14_e597_frame lin3e573_guard lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Definition LevelInv n bare q gd rho src :=
 let I:=reserve_at bare q in
 3<=n /\ c0 -[tm]->+ src /\ reserve_fits n bare q /\
 room_after n gd (3*p4 I)%Z /\
 src=DthAt (S n) (Fb1R (S n)) false gd (right_at bare q) /\
 nextHeight (level n)+3<=I /\ rho=gd mod 4.
Lemma fields_full n bare q gd rho src : LevelInv n bare q gd rho src ->
 fullEntry n (reserve_at bare q) src.
Proof.
 intros (N & P & R & G & E & B & _).
 split;[exact N|]. split;[exact P|]. split;[|exact B].
 exists bare,q,gd. exact (conj R (conj eq_refl (conj G E))).
Qed.
