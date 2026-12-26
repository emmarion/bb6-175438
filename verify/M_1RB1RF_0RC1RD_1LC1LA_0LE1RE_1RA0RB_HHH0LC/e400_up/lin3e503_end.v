From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3r20_jumpc lin3s7_blk lin3e9_unit.
From Coq Require Import List Arith Lia NArith ZArith Bool Znumtheory.
Import ListNotations.
From L3 Require Import lin3e15_cross lin3e503_price lin3e15_psi lin3e17_ddj lin3e17_bval lin3e22_climb.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma frozen_guard v : NF v ->
 (isS (okGS (v++[pDp]))=true <->
  solvent (Z.to_N (Ev (v++[pDp])+4)) 1 4 (length v)).
Proof.
 intro F. assert (V:Ev (v++[pDp])=(Z.of_N (Tv (v++[pD]))-4)%Z).
 { unfold Ev. rewrite (fex_app _ _ F),(nfrz_Dp _ F),!Tv_app.
   change (fex [pDp]) with 0. change (Tv [pDp]) with 0. change (Tv [pD]) with 0.
   cbn [length]. lia. }
 rewrite V,Z.sub_add,N2Z.id. set (y:=Tv (v++[pD])).
 assert (E:above_base y 1 (length v)=v).
 { pose proof (base_split y 1 (length v)) as A.
   replace (1+length v)%nat with (length (v++[pD])) in A by (rewrite length_app;cbn;lia).
   unfold y in A at 1. assert (D:NF [pD]) by repeat constructor. rewrite (lowW_Tv _ (proj2 (NF_app v [pD]) (conj F D))) in A.
   assert (B:lowW y 1=[pD]) by (apply (lowW_eq 1 v [pD]);[repeat constructor|reflexivity]).
   rewrite B in A. symmetry. exact (app_inv_tail _ _ _ A). }
 rewrite <-(enough_iff y 1 4 _ [pDp] eq_refl),E. reflexivity.
Qed.
Definition end_value P hb (T:Z) :=
 (2048*4^Z.of_nat (P-1)*(Z.of_nat (hdd hb)+1)+16-32*(4*T-8))%Z.
Theorem terminal_guard u P hb T :
 NF u -> (length u+2=P)%nat -> Z.of_N (Tv (u++[pB;pD]))=T ->
 (isS (okGS (wEof hb u))=true <-> solvent (Z.to_N (end_value P hb T)) 1 4 (P+3)).
Proof.
 intros F L <-.
 pose proof (Ev_wE hb u F) as V.
 rewrite (Ev_app u _ F) in V. change (Ev [pB;pDp;pB]) with 120%Z in V.
 change (4^Z.of_nat (length [pB;pDp;pB]))%Z with 64%Z in V.
 assert (X:end_value P hb (Z.of_N (Tv (u++[pB;pD])))=(Ev (wEof hb u)+4)%Z).
 { unfold end_value. rewrite Tv_app.
   replace (P-1)%nat with (S (length u)) by lia.
   change (4^N.of_nat (length [pB;pD])) with 16.
   change (Tv [pB;pD]) with 32. lia. }
 rewrite X.
 set (v:=shp (hdd hb) u++[mkp (lastlo (hdd hb) u) 0;pD;pC;pD;pC]).
 assert (E:wEof hb u=v++[pDp]) by (unfold v,wEof;rewrite <-app_assoc;reflexivity).
 assert (M:length v=(P+3)%nat) by (unfold v;rewrite length_app,shp_length;cbn;lia).
 rewrite E,<-M. apply frozen_guard. unfold v. apply NF_app. split;[apply shp_NF|].
 destruct (lastlo (hdd hb) u);repeat constructor.
Qed.
