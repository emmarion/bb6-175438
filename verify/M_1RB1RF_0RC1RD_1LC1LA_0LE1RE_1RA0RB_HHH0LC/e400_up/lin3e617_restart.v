From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e221_loop lin3e514_deficit lin3e525_bridge lin3e549_bounds lin3e555_age lin3e578_head lin3e584_plan lin3e599_stop lin3e612_all lin3e614_restart lin3e614_room lin3e614_tower lin3e617_kept lin3e617_resume lin3e91_chain lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e514_deficit lin3e549_bounds lin3e555_age lin3e578_head.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e525_bridge lin3e614_tower lin3e599_stop lin3e612_all lin3e584_plan lin3e614_room lin3e91_chain lin3b2_rle.
Local Open Scope nat_scope.
Local Opaque lin3e614_lift.resumeAt rootCall freeAt ageBase lin3e223_place.upperP lin3e540_touch.atDate.
From L3 Require Import lin3e614_restart lin3e617_kept lin3e617_resume.
Local Open Scope nat_scope.
Definition paidMerge n bare j rho dst :=
 let k:=level n in let e:=altitude k 1 in let h:=125+duration 2 in
 exists s R,kept 2 (upstairs k) (ageBase k) h (List.tl s) /\
   rootCall k h s /\
   snd (exitRear bare j e rho)=den R 0inf /\ freeAt n (Fb1R (S n)) R (callDate h) s dst.
Theorem paid_restart n bare j rho R z v c :
 let k:=level n in let e:=altitude k 1 in
 7<=k -> freeAt n (Fb1R (S n)) R (S requestDate) z c ->
 snd (exitRear bare j e rho)=den R 0inf ->
 linkedReturn k z v ->
 exists dst,c -[tm]->+ dst /\ paidMerge n bare j rho dst.
Proof.
 intros k e K H F (A & T). destruct (ample _ K) as (x & X & L).
 destruct (resume_kept n (Fb1R (S n)) R v 2 125 x z c K X L A T H)
    as (s & dst & W & B & P & V).
 exists dst. split;[exact P|]. exists s,R.
 exact (conj W (conj B (conj F V))).
Qed.
