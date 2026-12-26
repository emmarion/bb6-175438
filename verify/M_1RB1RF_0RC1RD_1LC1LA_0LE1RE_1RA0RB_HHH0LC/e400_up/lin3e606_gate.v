From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e123_tg lin3e206_toll lin3e358_entry lin3e476_step lin3e502_close lin3e91_sweep lin3e96_ind lin3e107_cfold lin3e91_chain lin3e221_loop lin3e597_frame lin3e573_guard lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Definition nextMark (bare:bool) (t a:Z) :=
 Z.to_nat ((t+(if bare then 1 else 2)-a) mod 4).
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
Inductive stamped (m:nat) : bool -> nat -> Z -> Q*tape -> Prop :=
| markerGate q c :
 reserve_fits m false q ->
 swForm (SwO q 1 c) ->
 (credit m+3*p4 (reserve_at false q)<=Z.of_N (aO 1 c))%Z ->
 stamped m false q (Z.of_N c) (swCfg m (SwO q 1 c))
| frozenGate q c r I W G n :
 reserve_fits m true q ->
 Nat.odd m=true -> 64<=q -> (1<=c)%Z ->
 (credit m+12*Z.of_nat q+12<=p4 (q-17))%Z ->
 fitsT (K1,[],q,I) ((K1,0,q,r),c) -> Rep (K1,[],q,I) W G ->
 stamped m true q (Z.of_nat (n+cl K1 [] W+N.to_nat G)+I)%Z
   (cfgS (K1,[],q,I) W (Lpin m) n ([S0]^^(N.to_nat G) *> 0inf)).
