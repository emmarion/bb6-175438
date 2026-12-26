From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e41_fin lin3e39_inst lin3e228_free lin3e255_clock lin3e255_tick lin3e38_up lin3e228_two lin3e34_tr lin3e372_split lin3e40_l3 lin3e255_pulse lin3e256_stack lin3e244_move.
Import ListNotations.
From L3 Require Import lin3e372_fresh.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma upper_slot ka r st :
 digit st<3 -> capS lam3 (kap3K ka) (M3K ka) r (rsOf st) ->
 let st':=advance3 ka r st in
 hasSpace st /\ tick [d3K ka 0 0 0] r [st] [st'] /\
 digit st'=S (digit st) /\ length (rsOf st')<=S (length (rsOf st)).
Proof.
 intros E F st'.
 assert (Free:hasSpace st).
 { destruct st as [[[rs G] [a|]] [b|]];try exact I. change (3<3) in E. lia. }
 pose proof (space_tick ka r st Free F) as Tick. fold st' in Tick.
 split;[exact Free|]. split;[exact Tick|].
 assert (P:Pulse [d3K ka 0 0 0] [st] [st']) by (exists 0%Z,r,0%N;exact Tick).
 destruct (pulse_head _ _ _ _ _ P) as (s & t & L & D & M & _).
 injection L as <- _. rewrite D,Nat.mod_small by lia.
 rewrite M. destruct (Nat.even (digit st));split;lia.
Qed.
Lemma refused_pair d e s z ka i t :
 bothPresent s -> digit z=3 -> refused [d;e] ka i t [s;z].
Proof.
 intros B H.
 assert (U:bothPresent z).
 { destruct z as [[[rs G] [a|]] [b|]];try exact I;discriminate. }
 destruct s as [[[rs G] [g|]] [f|]];try contradiction.
 assert (F:forall x r, upT closedTop [e] x r [z] []=None) by (intros;apply top_full;exact U).
 unfold refused. remember [e] as ds in F |- *. cbn [upT]. unfold upSd,upSP,upSF. cbv zeta.
 match goal with |- context [match ?car with Some _ => _ | None => _ end] =>
    let ty:=type of car in unify ty (option (list Z * Z * Z)); destruct car as [[[rs1 y] u]|] end;
    [rewrite F|];reflexivity.
Qed.
