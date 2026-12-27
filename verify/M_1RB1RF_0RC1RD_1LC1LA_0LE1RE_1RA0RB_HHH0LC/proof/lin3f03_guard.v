From L3 Require Import e184_to_e227_upper e20_to_ex5_tie e259_to_i38_budget e308_factor_to_test e450_to_xi2_site e477_to_f03_head e74_to_e196_spill
 e83_to_e89_tokj e89_to_e701_range.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e134_tok lin3e368_origin lin3e36_res.
Import lin3e134_tok lin3e137_cnt lin3e308_gate lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e700_space lin3e224_class lin3e787_stop
 lin3f01_trail lin3f01_enter lin3e699_guard lin3e699_pin lin3f01_site lin3f01_guard lin3f03_head.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex headFits measured.
Definition tailFour k q mode :=
 let y:=measured k q in let a:=(2^pK k)%Z in
 match mode with
 | CrossOne=>(1021*a<=1280*y \/ a<=4*y)%Z
 | CrossTwo=>(a<=1280*y \/ a<=4*1021*y)%Z
 | CrossThree=>(a<=1280*256*y \/ a<=4*256*1021*y)%Z
 | CrossFour=>(a<=1280*256*1021*y \/ a<=4*1021*256*1021*y)%Z
 | MergeTwo=>(28*1021*y<a)%Z
 | MergeFour=>False
 end.
Lemma fits_four n q x t :
 let ka:=level n in let k:=18+4*q in let j:=firstIndex false k in
 partialSpace n q -> 2*(18+4*q)+12<=cntA (S n) false -> x<=3 -> 1<=t ->
 forall i,i+2=j+2*x -> expOK i (2+t) ->
 ((2^pK ka<=1280*Yq ka i (1+t))%Z \/ (2^pK ka<=1024*Yq ka i (2+t))%Z) ->
 headFits n (k+x) t.
Proof.
 intros ka k j Room Room2 X T i I E Y.
 destruct (turn_facts n q Room) as (K & J & _ & I0 & F & Count).
 fold ka in K,I0. fold k in I0,Count,Room2. fold j in J.
 destruct (index_facts ka k x I0) as (_ & A4 & Xa & Ei & _). fold j in Ei.
 assert (Eq:i0K ka+(trailIndex ka (k+x)-2)=i) by lia.
 refine (head_four n (k+x) (trailIndex ka (k+x)) t A4 T Xa ltac:(lia) _ _);
   fold ka;rewrite Eq;assumption.
Qed.
Theorem four_guard n q mode :
 let k:=level n in
 partialSpace n q -> 2*(18+4*q)+12<=cntA (S n) false ->
 tailFour k q mode -> tailGuard n q mode.
Proof.
 intros ka Room Room2 H.
 destruct (turn_facts n q Room) as (K & J & E & _).
 fold ka in K,J,E.
 set (k:=18+4*q) in *. set (d:=3+2*(q+2)) in *. set (j:=firstIndex false k) in *.
 assert (U:Yq ka j (2+d)=measured ka q).
 { rewrite J. exact (meter_formula ka (q+2)). }
 unfold largeExp in E.
 assert (I2:forall i c,(0<=lin3e134_tok.expZ i c)%Z -> Yq ka (i+2) c=(256*Yq ka i c)%Z)
   by (intros i c;apply (lin3e134_tok.Yq_i2 ka K)).
 assert (J1:forall i c,2<=c -> (0<=lin3e134_tok.expZ i (S c))%Z ->
   (256*Yq ka i (S c)=1021*Yq ka i c)%Z) by (intros i c;apply (lin3e134_tok.Yq_j1 ka K)).
 assert (Pos:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 cbv beta iota zeta delta [tailFour] in H. fold ka in H. rewrite <-U in H.
 destruct mode;cbv beta iota zeta delta [tailGuard];fold ka k d j.
 -
   replace k with (k+0) by lia.
   assert (Ej:j=(j-2)+2) by (unfold j,firstIndex,origin,k;lia).
   pose proof (I2 (j-2) (2+d) ltac:(unfold lin3e134_tok.expZ;lia)) as A.
   pose proof (J1 (j-2) (1+d) ltac:(unfold d;lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B.
   rewrite <-Ej in A. change (S (1+d)) with (2+d) in B.
   apply (fits_four n q 0 d Room Room2 ltac:(clear;lia) ltac:(unfold d;(clear - Ej J j;lia)) (j-2) ltac:(fold k j;(clear - Ej J j;lia))).
   + unfold expOK. lia.
   + fold ka. destruct H as [H|H];[left|right];lia.
 -
   replace (S k) with (k+1) by lia.
   pose proof (J1 j (2+d) ltac:(clear - d;lia) ltac:(unfold lin3e134_tok.expZ;(clear - J d j;lia))) as B.
   change (S (2+d)) with (2+S d) in B.
   apply (fits_four n q 1 (S d) Room Room2 ltac:(lia) ltac:(lia) j ltac:(fold k j;lia)).
   + unfold expOK. lia.
   + fold ka. change (1+S d) with (2+d). destruct H as [H|H];[left|right];(clear - B H U d j ka;lia).
 -
   pose proof (J1 j (2+d) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B.
   pose proof (I2 j (2+S d) ltac:(unfold lin3e134_tok.expZ;lia)) as A.
   change (S (2+d)) with (2+S d) in B.
   unfold lin3e308_gate.amount. lia.
 -
   replace (S (S k)) with (k+2) by lia.
   pose proof (I2 j (2+d) ltac:(unfold lin3e134_tok.expZ;lia)) as A.
   pose proof (J1 (j+2) (2+d) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B.
   change (S (2+d)) with (2+S d) in B.
   apply (fits_four n q 2 (S d) Room Room2 ltac:(lia) ltac:(lia) (j+2) ltac:(fold k j;lia)).
   + unfold expOK. lia.
   + fold ka. change (1+S d) with (2+d). destruct H as [H|H];[left|right];lia.
 -
   replace (S (S (S k))) with (k+3) by lia.
   pose proof (J1 j (2+d) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B0.
   change (S (2+d)) with (2+S d) in B0.
   pose proof (I2 j (2+S d) ltac:(unfold lin3e134_tok.expZ;lia)) as A0.
   pose proof (I2 (j+2) (2+S d) ltac:(unfold lin3e134_tok.expZ;lia)) as A1.
   replace (j+2+2) with (j+4) in A1 by lia.
   pose proof (J1 (j+4) (2+S d) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B.
   change (S (2+S d)) with (2+S (S d)) in B.
   apply (fits_four n q 3 (S (S d)) Room Room2 ltac:(lia) ltac:(lia) (j+4) ltac:(fold k j;lia)).
   + unfold expOK. clear - J d j;lia.
   + fold ka. change (1+S (S d)) with (2+S d). destruct H as [H|H];[left|right];lia.
 - exact H.
Qed.
Theorem last_four n :
 let k:=level n in let q:=lastTurn k in
 6<=k -> tailFour k q (chooseStop k q) -> tailGuard n q (chooseStop k q).
Proof.
 intros k q K H. exact (four_guard n q _ (room_to_cross n K) (last_room n K) H).
Qed.
Lemma arith_four k q mode : tailArith k q mode -> tailFour k q mode.
Proof.
 assert (Pos:(0<2^pK k)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 destruct mode;cbv beta iota zeta delta [tailArith tailFour];try (intro H;exact H);
   (intros [H|H];[left;exact H|right;lia]).
Qed.
