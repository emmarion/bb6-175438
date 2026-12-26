From BusyCoq Require TM.
From L3 Require lin3d31_orbit.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_relay.
Import ListNotations.
From L3 Require Import lin3e255_tick lin3e223_place lin3e221_loop lin3e229_facts lin3e229_test lin3e137_cnt lin3e369_depth lin3e368_origin lin3e230_loop lin3e222_child lin3e223_eight lin3r_rules lin3e224_cross lin3e236_measure lin3e230_tight lin3e9_unit lin3e230_enter.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem measure_both n irr k i t l Rt st c y w :
 let ka:=level n in let d:=balanceAt ka i t in
 TowerBoth n irr k i t l Rt [root ka 0 0 0] [st] c -> lin3e229_facts.fits ka d st -> passesU ka w d st -> funded ka y st ->
 exists dst, c -[tm]->+ dst /\ MeasuredAt ka 0 0 i t (restAt ka irr (cntA (S n) irr) k l) Rt st y dst.
Proof.
 intros ka d (_ & P & _ & _ & _ & G & A & s & m & u & x & B & C & ->) F W Y.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct st as [[[rs L] [g|]] [gf|]];try contradiction.
 assert (EL:L=bigSix ka) by exact (proj1 (proj2 (proj1 P))). subst L.
 pose proof (relay_guard _ _ _ _ _ _ _ K G A B C) as D.
 pose proof (proj1 C) as T. rewrite upperSize in D,T.
 set (gap:=newGap ka (nextEight i) (twoExtra t) s m).
 set (R:=N.of_nat (afterChild ka gap)).
 assert (E:(Z.of_N R-Z.of_N (bOf (S (upperP ka)) u)=d)%Z).
 { unfold R,gap,d. fold ka in D. lia. }
 destruct (fire_measured ka w d rs g gf u x R y K T E P F W Y)
   as (Bs & rho & v & s2 & inc & Z0 & H & J & L0 & Run).
 specialize (Run (relayLeft ka 0 0 i t (restAt ka irr (cntA (S n) irr) k l)) Rt).
 unfold upAt at 1 in Run. unfold R in Run. rewrite Nat2N.id in Run.
 unfold ascent. rewrite upperSize. rewrite lin3d31_orbit.phiO_N in Run.
 eexists. split;[exact Run|].
 exists rs,g,gf,u,x. exists Bs,rho,v,s2,inc.
 exact (conj eq_refl (conj C (conj Z0 (conj H (conj J (conj L0 eq_refl)))))).
Qed.
