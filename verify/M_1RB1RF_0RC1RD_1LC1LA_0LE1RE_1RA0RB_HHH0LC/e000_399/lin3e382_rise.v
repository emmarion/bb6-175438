From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_relay lin3e255_tick lin3e221_loop lin3e236_turns lin3e137_cnt lin3e369_depth lin3e368_origin lin3e20_zone lin3e228_two lin3r_rules lin3e372_split lin3e236_deposit lin3e256_join lin3e243_place lin3e378_visit lin3e245_last lin3e245_fund lin3e245_test lin3e245_meet lin3e245_rise lin3e379_contact.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem rise_both n irr k i t l R rs y d st v c edge :
 let ka:=level n in
 let left:=restAt ka irr (cntA (S n) irr) (k+12) l in
 passes3 ka 3 d st -> funded3 ka v st -> fits3 ka d st ->
 paired n irr k i t l R rs y d st c ->
 fullRow ka i t rs y 3 ->
 TowerBoth n irr (k+12) (i+24) (t+6) l R (specs ka 3) [triple ka i t rs y;st] edge ->
 exists dst, edge -[tm]->+ dst /\
 rise4 ka 0 0 i t (length rs) left R d st v 3 dst.
Proof.
 intros ka left P Fund Fit
    (Ne & Low & Sync & Bal & Al & _) Full (_ & U & Rel).
 set (Rt:=runsZ (front3 ka) (zone3 ka st) R).
 assert (One:TowerBoth n irr (k+12) (i+24) (t+6) l Rt [root ka 0 0 0] [triple ka i t rs y] edge).
 { split;[exact (conj (proj1 U) (conj I I))|exact (conj U Rel)]. }
 destruct (meet_refused n irr k i t l Rt rs y edge Low Ne Full One)
    as (mid & Run & Meet).
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (fourth_meet ka 0 0 i t left R rs y _ st v 3 mid K Al Fit P Fund Bal Meet)
    as (src & X & At).
 exists src. split;[exact (progress_trans _ _ _ _ Run X)|].
 destruct Full as (_ & _ & Pass & Ready).
 replace (i+24) with (thrice nextEight i) in Pass by (unfold thrice,twice,nextEight;lia).
 replace (t+6) with (thrice twoExtra t) in Pass by (unfold thrice,twice,twoExtra;lia).
 exists rs,y. exact (conj eq_refl (conj Ne (conj Ready (conj Sync (conj Pass At))))).
Qed.
