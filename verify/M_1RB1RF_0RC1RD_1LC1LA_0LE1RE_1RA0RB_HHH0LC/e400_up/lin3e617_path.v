From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e42_fast lin3e565_seed lin3e570_row lin3e570_ready lin3e570_chain lin3e583_pass lin3e583_block lin3e583_chain.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition chain := list (ldat*Z).
Fixpoint clockAt (ds:chain) j :=
 match ds with []=>j | _::xs=>thirdDate (clockAt xs j) end.
Fixpoint ticks (ds:chain) (q:nat) :=
 match ds with []=>q | _::xs=>4*ticks xs q end.
Fixpoint due (ds:chain) j : Prop :=
 match ds with
 | []=>True
 | (d,r)::xs=> (forall i,i<=clockAt xs j -> routePaid d r i) /\ due xs j
 end.
Inductive callers : chain -> nat -> (nat->Z) -> list lev ->
                    nat -> (nat->Z) -> nat -> list lev -> Prop :=
| noCaller P f j t : callers [] P f t P f j t
| oneCaller d r xs z w C g j t :
 RegA (dP d) -> overRow d r (clockAt xs j) z w ->
 callers xs (Pnx (dP d)) (childClock d r) w C g j t ->
 callers ((d,r)::xs) (dP d) (rowIn d r) z C g j t.
Lemma clock_ticks ds j q : clockAt ds (j+q)=clockAt ds j+ticks ds q.
Proof.
 induction ds as [|a s IH];[reflexivity|].
 cbn [clockAt ticks]. rewrite IH. unfold thirdDate. lia.
Qed.
Theorem calls_continue ds P f z C g j t :
 callers ds P f z C g j t -> forall q a p b e v,
 due ds (j+q) -> routeActions C g j q a p t b e v ->
 exists w,routeActions P f (clockAt ds j) (ticks ds q) a p z b e w /\
     callers ds P f w C g (j+q) v.
Proof.
 intro A. induction A as [P f j t|d r xs z w C g j t R O X IH];intros q a p b e v D U.
 - exists v. split;[exact U|constructor].
 - destruct D as [L B]. rewrite clock_ticks in L.
   destruct (IH q a p b e v B U) as (w1 & T & Y).
   destruct (route_chain _ _ _ _ _ _ _ _ _ _ _ R L O T) as (s & Run & End).
   exists s. split;[exact Run|]. apply (oneCaller d r xs s w1 _ _ _ _ R);[rewrite clock_ticks;exact End|exact Y].
Qed.
