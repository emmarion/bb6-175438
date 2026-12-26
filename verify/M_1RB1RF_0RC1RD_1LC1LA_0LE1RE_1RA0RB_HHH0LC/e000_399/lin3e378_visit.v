From BusyCoq Require BB62 TM.
From L3 Require lin3e137_cnt lin3e20_zone lin3e221_loop lin3e226_space lin3e227_relay lin3e228_loop lin3e228_two lin3e229_window lin3e236_deposit lin3e236_fresh lin3e236_push lin3e236_turns lin3e237_affine lin3e237_amount lin3e237_next lin3e238_guard lin3e243_place lin3e244_cap lin3e255_four lin3e255_prepare lin3e255_run lin3e255_tick lin3e256_join lin3e256_route lin3e369_depth lin3e376_meet lin3e39_inst lin3e39_link lin3e41_fin lin3e93_sweep lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e39_link.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_fin lin3e39_inst lin3e228_loop lin3e227_relay lin3e255_tick lin3e221_loop lin3e255_run lin3e236_push lin3e236_turns lin3e229_window lin3e137_cnt lin3e369_depth lin3e20_zone lin3e228_two lin3r_rules lin3e236_fresh lin3e236_deposit lin3e226_space lin3e237_affine lin3e237_amount lin3e237_next lin3e238_guard lin3e376_meet lin3e255_four lin3e255_prepare lin3e256_join lin3e256_route lin3e244_cap lin3e243_place lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition paired n irr k i t l R rs y r st c :=
 let ka:=level n in
 rs<>[] /\ (p4 (exitSize n)<=Z.of_nat y)%Z /\
 synced ka (last rs 0%Z) (Z.of_nat (y-2)) /\
 balance3 ka (last rs 0%Z) (Z.of_nat (y-2))=r /\
 aligned3 ka r st /\
 TowerBoth n irr k i t l R (specs ka 3) [freshL rs y;st] c.
Local Opaque tick lin3e41_tow.TInv lin3e369_relay.RelayAt lin3e228_free.Aligned balanceAt scG path.
Theorem visit n irr k i t l R rs y r st c st' :
 let ka:=level n in let ds:=specs ka 3 in
 lifts ka 3 -> window ka i t 5 -> length rs<=32 ->
 2*(k+16)<=cntA (S n) irr ->
 allows3 ka r -> tick [d3K ka 0 0 0] r [st] [st'] ->
 aligned3 ka (scG lam3 (kap3K ka) r) st' ->
 paired n irr k i t l R rs y r st c ->
 exists xs v dst,
 length xs=length rs+2 /\
 path 4 ds ka i t [freshL rs y;st]=Some [freshL xs v;st'] /\
 c -[tm]->+ dst /\
 paired n irr (k+16) (i+32) (t+8) l R xs v (scG lam3 (kap3K ka) r) st' dst.
Proof.
 intros ka ds L W B J A Act Next (Ne & Low & Sync & Bal & Al & H).
 pose proof H as (Inv & U & Rel).
 set (Rt:=runsZ (front3 ka) (zone3 ka st) R).
 assert (One:TowerBoth n irr k i t l Rt [root ka 0 0 0] [freshL rs y] c).
 { split;[exact (conj (proj1 U) (conj I I))|exact (conj U Rel)]. }
 destruct (meet_both n irr k i t l Rt rs y c Low Ne L W ltac:(lia) ltac:(lia) One)
   as ((_ & _ & Pass & Ready) & mid & _ & Meet).
 replace (i+24) with (thrice nextEight i) in Pass by (unfold thrice,twice,nextEight;lia).
 replace (t+6) with (thrice twoExtra t) in Pass by (unfold thrice,twice,twoExtra;lia).
 destruct (route32 n 0 0 i t _ rs y r st st' Rt mid 3 Ne Ready Pass Sync Bal Al A Act Meet)
   as (_ & b & Tick & Credit & S0a & Eq).
 set (xs:=after3 ka i t rs y) in *.
 pose proof (prepare32 ka i t (ka+5) (ka+6) 3 [d3K ka 0 0 0] rs y [st] _ Ready Tick) as X.
 destruct (depth_both 5 ltac:(lia) n irr k i t l R (ka+5) (ka+6) 3 [d3K ka 0 0 0]
   _ _ c 2 (specs_ok ka 3 ltac:(unfold ka,level;lia)) (le_n _) W J X H)
   as (_ & dst & P & Two).
 assert (Len:length xs=length rs+2).
 { destruct (four_calls _ _ _ _ _ (path_calls _ _ _ _ _ _ _ X))
      as (s & rest & E & _ & M & _). injection E as <- _. exact M. }
 exists xs,(N.to_nat b),dst. split;[exact Len|]. split;[exact X|]. split;[exact P|].
 split;[intro E;rewrite E in Len;change (0=length rs+2) in Len;lia|].
 exact (conj (reenter3 n b Credit) (conj S0a (conj Eq (conj Next Two)))).
Qed.
