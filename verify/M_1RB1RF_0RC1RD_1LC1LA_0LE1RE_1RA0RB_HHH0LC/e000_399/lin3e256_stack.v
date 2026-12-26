From BusyCoq Require BB62.
From L3 Require lin3e228_free lin3e244_move lin3e255_tick lin3e34_tr lin3e38_up lin3e39_inst lin3e40_l3 lin3e41_fin lin3e41_tow lin3r_round.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e41_fin lin3e39_inst lin3e228_free.
Import ListNotations.
From L3 Require Import lin3e255_tick lin3e38_up lin3e40_l3 lin3e244_move lin3e34_tr.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.PK lin3e20_zone.Pnx lin3e39_link.scG kapT lamT lin3e38_lvl.PL.
Lemma space_tick ka d st :
 hasSpace st -> capS lam3 (kap3K ka) (M3K ka) d (rsOf st) ->
 tick [d3K ka 0 0 0] d [st] [advance3 ka d st].
Proof.
 intros H C. apply Z.leb_le in C.
 destruct st as [[[rs G] [g|]] [f|]];[contradiction|..].
 all: change (capSb lam3 (kap3K ka) (M3K ka) d rs=true) in C;
   unfold tick;cbn [upT];unfold upSd,upSP,upSF;
   cbn [d3K dlam dkap dM dP]; unfold lam3,kap3K in C;rewrite C;reflexivity.
Qed.
Local Opaque tick Aligned lin3e227_relay.balanceAt lin3e238_guard.allows3 advance3.
