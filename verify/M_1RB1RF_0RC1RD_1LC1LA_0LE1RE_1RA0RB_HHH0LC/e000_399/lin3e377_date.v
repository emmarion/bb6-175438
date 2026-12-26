From L3 Require lin3e221_loop lin3e223_cycle lin3e227_relay lin3e236_deposit lin3e236_fresh lin3e236_push lin3e238_cross lin3e242_limit lin3e255_tick lin3e257_budget lin3e262_seed lin3e263_age lin3e283_age lin3e368_opening lin3e369_depth lin3e371_end lin3e374_dates lin3e375_size lin3e377_exit lin3e41_fin.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_fin lin3e227_relay lin3e223_cycle lin3e255_tick lin3e221_loop lin3e236_push lin3e369_depth lin3e371_end lin3e368_opening lin3e374_dates lin3e236_fresh lin3e236_deposit lin3e257_budget lin3e375_size lin3e263_age lin3e283_age lin3e238_cross lin3e242_limit.
Import ListNotations.
From L3 Require Import lin3e377_exit lin3e262_seed.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition twoMode := Stamp (established 8 1 0) 0 0.
Definition twoClock n l R v c :=
 DatedBoth n (branch n) l R (twoD (level n) 3 3) 8 twoMode 0 (brief (freshL [] v)) c.
Local Opaque lin3e34_tr.InvL lin3e41_cyc.LinkD lin3e41_tow.LK lin3e369_relay.RelayAt lin3e20_zone.denZ lin3e228_free.Aligned.
Lemma date_two n l R v c rs y :
 let ka:=level n in let irr:=branch n in
 let k:=pairsB irr 2 4 in let i:=indexB irr 2 4 in let t:=waitB irr 2 4 in
 length rs=6 ->
 TowerBoth n irr (fourMore (k+28)) (fourth nextEight (i+32)) (fourth twoExtra (t+8))
   l R (twoD ka 3 3) [freshL rs y;freshL [] v] c -> twoClock n l R v c.
Proof.
 intros ka irr k i t Len H.
 assert (K:3<=ka) by (unfold ka,level;lia).
 refine (enter_both n irr l R (ka+5) (ka+6) 3 [lin3e262_seed.middle ka 3]
    [freshL rs y;freshL [] v] 8 twoMode 0 _ c _ _ _).
 - split;[exact (root_ok _ _ _ _ K)|].
   split;[exact (ch23_K ka _ _ _ _ _ _ K)|exact (tow3_K ka _ _ _ K)].
 - exact (conj (conj I (conj eq_refl Len))
    (conj (conj I (conj eq_refl eq_refl)) (conj eq_refl eq_refl))).
 - assert (Eq:fourMore (k+28)=pairsB irr 8 0) by (unfold k;destruct irr;reflexivity).
   assert (I1:fourth nextEight (i+32)=indexB irr 8 0) by (unfold i;destruct irr;reflexivity).
   assert (T1:fourth twoExtra (t+8)=waitB irr 8 0) by (unfold t;destruct irr;reflexivity).
   rewrite Eq,I1,T1 in H. exact H.
Qed.
Definition shape n :=
 endSize (branch n) (even4 (level n)) (middleSize n).
Lemma shape_room n :
 let P:=front3 (level n) in P+P+6<=shape n.
Proof.
 intro P. pose proof (middle_room n) as (_ & A & _).
 unfold shape,endSize,finalSize,endHeight,even4. fold P in A |- *.
 destruct (branch n);lia.
Qed.
