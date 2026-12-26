From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e257_gate lin3e257_budget lin3e257_forget lin3e259_shape lin3e258_scale lin3e257_peak.
Import ListNotations.
From L3 Require Import lin3e228_free.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque sizeTest outR scaleR localNext.
Lemma partial_orbit d s r i :
 LvD d -> fixedClass d -> InvLd d s -> Firstd d r (rsOf s) ->
 let p:=phaseR (brief s) in
 (forall j,p+j<3 -> (sizeTest d (atR d j (r,brief s))<=dM d)%Z) ->
 p+i<=3 -> exists t a, InvLd d t /\ Firstd d a (rsOf t) /\
   atR d i (r,brief s)=(a,brief t).
Proof.
 intros D K H F p U. induction i as [|i IH];intro L.
 - exists s,r. exact (conj H (conj F eq_refl)).
 - destruct (IH ltac:(lia)) as (t & a & T & R & E).
   assert (P:phaseR (brief t)=p+i).
   { pose proof (phase_at d r (brief s) i) as V.
     unfold p in *. rewrite E,Nat.mod_small in V by lia. exact V. }
   assert (W:hasSpace t).
   { destruct t as [[[rs G] [g|]] [gf|]];try exact I.
     change (3=p+i) in P. lia. }
   specialize (U i ltac:(lia)). rewrite E in U.
   assert (M:roomR d a (length (rsOf t))).
   { apply (proj2 (scalar_room d t a D T R)).
     rewrite <-marker_brief. exact U. }
   destruct (class_next d t a D K T R W M) as [I0 J].
   exists (slot d a t),(scaleR d a). split;[exact I0|]. split;[exact J|].
   change (moveR d (atR d i (r,brief s))=(scaleR d a,brief (slot d a t))).
   rewrite E,slot_next by assumption. reflexivity.
Qed.
