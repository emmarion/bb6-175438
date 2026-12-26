From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e34_tr lin3e41_tow lin3e514_deficit lin3e551_path lin3e551_read lin3e556_run lin3e558_quiet lin3e569_track lin3e570_lift lin3e617_path lin3e636_base lin3e636_ports.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e34_tr lin3e41_tow lin3e221_loop lin3e223_place lin3e570_lift lin3e551_read lin3e551_path lin3e558_quiet lin3e569_track lin3e514_deficit lin3e556_run lin3e617_path lin3e636_ports lin3e636_base.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowIn lin3e540_touch.atDate lin3e525_bridge.freeAt upperP.
Definition flexible P (A:visitState) :=
 forall R j z c T w, A R j z c -> runsZ P z R=runsZ P w T -> A T j w c.
Lemma slots_tail d r u G z t R w T :
 emptySlots d r u G z t ->
 runsZ (Pnx (dP d)) t R=runsZ (Pnx (dP d)) w T ->
 exists y,emptySlots d r u G y w /\ runsZ (dP d) z R=runsZ (dP d) y T.
Proof.
 intros ((((rs & B & a & b & t' & -> & S0 & L) & E) & V) & M & H) Eq.
 change (t'=t) in H. subst t'. exists (lvOf (dP d) (rs,B,a,b)::w). split.
 - split.
   + split.
     * split.
       -- exists rs,B,a,b,w. exact (conj eq_refl (conj S0 L)).
       -- unfold exactCount in *. rewrite visible_row in E |- *. exact E.
     * unfold stocked in *. rewrite visible_row in V |- *. exact V.
   + rewrite visible_row in M |- *. exact (conj M eq_refl).
 - cbn [runsZ lvOf]. rewrite Eq. reflexivity.
Qed.
Theorem flexible_child P A d r h :
 P=dP d -> flexible P A -> flexible (Pnx P) (shifted A d r h).
Proof.
 intros -> F R j z c T w (v & B & H) E.
 destruct (slots_tail _ _ _ _ _ _ _ _ _ B E) as (y & L & Eq).
 exists y. exact (conj L (F _ _ _ _ _ _ H Eq)).
Qed.
Lemma callers_tail D P f z C g j t R w T :
 callers D P f z C g j t -> runsZ C t R=runsZ C w T ->
 exists y,callers D P f y C g j w /\ runsZ P z R=runsZ P y T.
Proof.
 intro H. induction H as [P f j t|d r xs z v C g j t A B H IH];intro E.
 - exists w. exact (conj (noCaller _ _ _ _) E).
 - destruct (IH E) as (a & C0 & U).
   destruct (slots_tail _ _ _ _ _ _ _ _ _ B U) as (b & M & N).
   exists b. exact (conj (oneCaller _ _ _ _ _ _ _ _ _ A M C0) N).
Qed.
Theorem clock_flexible n D P g : flexible P (clockState n D P g).
Proof.
 intros R j t c T w (z & (Head & v & F & Y) & H & Free) E.
 destruct (callers_tail _ _ _ _ _ _ _ _ _ _ _ H E) as (a & B & M).
 destruct Head as (rs & G & x & y & tail & -> & S0 & L).
 exists (lvOf (upperP (level n)) (rs,G,x,y)::a). split.
 - split.
   + exists rs,G,x,y,a. exact (conj eq_refl (conj S0 L)).
   + exists v. split;[exact F|]. unfold sight in Y |- *. rewrite visible_row in Y |- *. exact Y.
 - split;[exact B|]. refine (change_tail _ _ _ _ _ _ _ _ _ Free).
   cbn [List.tl] in M. unfold upstairs in M. cbn [lvOf runsZ]. rewrite M. reflexivity.
Qed.
