From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3d27_death lin3e13_turn lin3e20_asc lin3e223_place lin3e223_token lin3e486_front lin3e494_front lin3e494_place lin3e506_follow lin3e506_wipe lin3e9_inv lin3e9_ret lin3r_round lin3w_wipe lin3e137_cnt lin3e20_zone lin3e213_pair lin3e221_loop lin3e222_pair lin3e224_rear lin3e360_open lin3e500_amount lin3e500_join lin3e500_rise lin3e500_up lin3e506_cycle lin3e506_move lin3e92_inv lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma place_returned_word ka b t X l r ts Bs out :
 6<=ka -> 2*(2+t)+5<=b+2<=12*ka -> lowerTrail ka (b+2) t ->
 (3*p4 (upperP ka)<=Z.of_N X)%Z ->
 lin3w_wipe.startsPO' ts=true -> ge2 Bs ->
 gapsR Bs (rs (tl0 ts) r)=[S0]^^(N.to_nat (X-2)) *> out ->
 let i:=b+2 in let w:=lowerGap ka i t X in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 lin3w_wipe.CHr (ls (ls (two_in ka b l) (btoks (stripe ka b t))) (btoks Bs))
      [] ts r -[tm]->+ placed ka i (S t) l w out.
Proof.
 intros K F J U V GE Gap i w.
 pose proof (btoks_ge2 Bs GE) as OK.
 pose proof (walk_blocks Bs ts r V GE) as Side. rewrite Gap in Side.
 destruct (place_under ka b t X l out _ ts r K F J U OK V Side) as (T & _ & P).
 split;[exact T|]. rewrite !lin3d27_death.CHr_ls. exact P.
Qed.
Definition returnPoint_word n Fb b u Bs ts r :=
 lin3w_wipe.CHr
   (ls (ls (from_index (S n) Fb (b+8)) (btoks (stripe (level n) (b+6) (S (S u))))) (btoks Bs))
   [] ts r.
Theorem shift_return_word n Fb b u s m Bs ts r out :
 let ka:=level n in
 6<=ka -> 2*(2+u)+5<=b -> b+14<=12*ka -> b+16<=cntA (S n) false ->
 stripeGate ka b u -> carryData ka b u s m -> lin3w_wipe.startsPO' ts=true -> ge2 Bs ->
 gapsR Bs (rs (tl0 ts) r)=[S0]^^(N.to_nat (bigToken s m-2)) *> out ->
 onStripe n Fb (returnPoint_word n Fb b u Bs ts r) b u out.
Proof.
 intros ka K I J Count (Tr & Cy & d & H & Test) C V GE Gap.
 set (j:=b+8) in *. set (e:=S (S u)) in *.
 assert (D:2*(2+u)+5<=b /\ b+6<=12*ka) by lia.
 pose proof (amount_from_child ka b u s m K D C) as A.
 rewrite (saved_exact ka b u s m K D C) in Gap.
 set (l:=from_index (S n) Fb (b+16)).
 set (L:=two_in ka j (two_in ka (j+2) (two_in ka (j+4) l))).
 destruct (place_returned_word ka (b+6) e (saved_amount ka b u) L r ts Bs out K
   ltac:(unfold e;lia) ltac:(replace (b+6+2) with j by (unfold j;lia);exact Tr)
   (proj1 A) V GE Gap) as (F & Move).
 replace (b+6+2) with j in F,Move by (unfold j;lia).
 assert (Z:S (S (sizeM ka))<=upperP ka)
  by (rewrite (proj1 (sizes_upper ka));unfold sizeM,PEof;lia).
 destruct (full_cycle ka j e (lowerGap ka j e (saved_amount ka b u)) l out (upperP ka)
   K ltac:(unfold j,e;lia) ltac:(unfold j;lia) Cy Z F)
   as ((W & G) & (B & _) & rho & a & Pay & Run).
 destruct (tested_ascent ka j (2+e) d (produced ka j e) rho a (saved_gap ka b u)
   l (stripe ka (j+6) (S (S e))) out K ltac:(lia)
   ltac:(unfold expOK,j,e;lia) ltac:(unfold j;lia) H Test W Pay G B)
   as (_ & s' & x & C' & End).
 split;[exact (amount_from_child ka j e s' x K ltac:(unfold j,e;lia) C')|].
 exists s',x. split;[exact C'|].
 split;[exact (saved_balance ka b u s' x K (conj (proj1 D) J) A C')|].
 unfold returnPoint_word. rewrite (four_from n Fb b Count).
 exact (progress_trans _ _ _ _ Move (progress_trans _ _ _ _ Run End)).
Qed.
