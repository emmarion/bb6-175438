From L3 Require lin3e229_window lin3e245_window lin3e255_tick lin3e262_seed lin3e267_class lin3e283_scheme lin3e287_level lin3e288_table lin3e369_depth lin3e388_link lin3e390_depth lin3e390_guard lin3e41_fin lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e262_seed.
Import ListNotations.
From L3 Require Import lin3e283_scheme lin3e390_depth lin3e245_window lin3e369_depth lin3e388_link lin3e390_guard lin3e287_level lin3e41_fin lin3e229_window lin3e267_class lin3e255_tick lin3e288_table.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition payTable ka w := table_at ka 3 (ka+7) (ka+8) 3 (ka+9) (ka+10) w.
Lemma four_ready ka w :
 let D:=payTable ka w in 3<=ka ->
 TowD (descriptors 2 D++[D 3]).
Proof.
 intros D K. split;[apply root_ok;exact K|].
 split;[apply ch23_K;exact K|]. split;[exact (proj1 (proj2 (proj2 (sizes_ok ka 3 3 K))))|].
 split;[apply ch34_K;exact K|]. apply tow45_K;exact K.
Qed.
Lemma lower_rows ka w :
 3<=ka -> lifts ka 3 -> lifts3 ka 3 -> uniform 2 (payTable ka w).
Proof.
 intros K L M i I. pose proof (high_uniform ka K L M i I) as G.
 destruct i as [|[|i]];[exact G|exact G|lia].
Qed.
Lemma move_window n irr k i t l R c d f s z y mode Q top
 cl P h b a u v M e j m x p w :
 let g:=mkLd cl P h b a u v M e j m 0 0 0 in
 let g':=mkLd cl P h b a u v M e j m x p w in
 scheduled [d;f;g] [s;z;y] mode Q top ->
 TowerBoth n irr k i t l R [d;f;g] [s;z;y] c ->
 scheduled [d;f;g'] [s;z;y] mode Q top /\
 TowerBoth n irr k i t l R [d;f;g'] [s;z;y] c.
Proof. intros g g' X T. exact (conj X T). Qed.
Local Opaque scheduled TInv lin3e227_relay.balanceAt.
Lemma retune_three n irr k i t l R c ss mode Q top ka w :
 let ds:=threeD ka 3 in let ds':=descriptors 2 (payTable ka w) in
 scheduled ds ss mode Q top ->
 TowerBoth n irr k i t l R ds ss c ->
 scheduled ds' ss mode Q top /\ TowerBoth n irr k i t l R ds' ss c.
Proof.
 intros ds ds' X T.
 assert (H:length ss=3) by (rewrite <-(schedule_length ds ss mode Q top X);reflexivity).
 destruct ss as [|s [|z [|y [|q rest]]]];try discriminate.
 apply move_window;assumption.
Qed.
