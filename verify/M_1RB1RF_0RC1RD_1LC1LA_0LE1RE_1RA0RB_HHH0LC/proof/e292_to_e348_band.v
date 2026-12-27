(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c1_to_e25_sim d0_to_e12_ret e116_to_e208_marker e126_to_e402_gate e131_to_e197_turn e131_to_f44_vnil
 e213_to_e220_choice e229_to_e233_mark e229_to_e302_slope e234_to_h08_back e246_to_i25_sizes e292_to_e624_price e30_to_e40_chk e51_to_e111_item
 e51_to_e93_frz e52_to_e53_q3 e77_to_perf_ta e84_to_zq_form e93_to_e612_life e98_to_e240_wake m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e292_space.
Import lin3r_round lin3k_phi lin3b1_jump lin3e51_wakef lin3e93_frz lin3e240_wake lin3e201_budget lin3e126_frz2 lin3e51_vbf lin3e233_middle
 lin3e292_room lin3e51_blife lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition pad p := 8*Lp p+4*p+16-rl (Tp::T1::fzr (S p)).
Lemma even_space p : 20<=p ->
 exists Y, Tp::T1::Y=enc (phiO p (2*Lp p-2)) /\
 fzr (S p)=T0::T1::Y /\
 pad p+rl (Tp::T1::Y)=8*Lp p+4*p+9.
Proof.
 intro P. destruct (fzr_split (S p) ltac:(lia)) as (Y & E & F).
 replace (S p-1) with p in E by lia.
 exists Y. split;[exact E|]. split;[exact F|].
 pose proof (clO_le p (2*Lp p-2)) as H. unfold clO in H. rewrite <-E in H.
 pose proof (lin3e51_blife.Lp_ge p). unfold pad. rewrite F. cbn [rl rtl] in *. lia.
Qed.
Definition fuel q := 4*(mk2 (2*q+1) q+1)+32*q+40.
Definition light q := 4*(mf q+1)+12*q+12.
Lemma fuel_bounds q p I : separation q p -> lin3e233_middle.middle q I ->
 fuel q+3<=6*Lp p /\ light q+6<=6*Lp (S p) /\
 (Z.of_nat (fuel q)+6<=4*I+2 /\
 2*I+Z.of_nat (light q)+50<=8*p4 q /\ 8<=I)%Z.
Proof.
 intros S0 M. destruct (ranges _ _ _ S0 M) as (A & B & C & D & E & F & H).
 unfold debit in A. unfold wakeCost in F. unfold fuel,light. lia.
Qed.
End lin3e292_space.

Module lin3e292_even.
Import lin3r_rules lin3k_phi lin3e51_wakef lin3e82_word lin3e93_frz lin3e133_frzb lin3e107_cfold lin3e126_frz2 lin3e107_frzv lin3e233_word
 lin3e233_middle lin3e292_room lin3e292_space lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition even_wake q p I : sst :=
 (KE,[0],S q,((4*I+2)%Z-Z.of_nat (6*Lp p-3))%Z).
Theorem even_contact q p I g : separation q p -> lin3e233_middle.middle q I ->
 Nat.even (bres I)=true ->
 forall W G, Rep (firstOdd q I) W G -> forall l n r, exists W' G' n',
 Rep (even_wake q p I) W' G' /\
 cfgS (firstOdd q I) W l n ([S0]^^(N.to_nat G) *> fzB (S p) ([S0]^^((pad p)+g) *> r)) -[tm]->*
 cfgS (even_wake q p I) W' l n' ([S0]^^(N.to_nat G') *> fbehind p g r) /\
 n'+clS (even_wake q p I) W'+N.to_nat G'+length (fbL p g)=
 n+clS (firstOdd q I) W+N.to_nat G+length (fzBL (S p) ((pad p)+g)).
Proof.
 intros A M C W G R.
 destruct (fuel_bounds _ _ _ A M) as (U & V & D & B & J).
 destruct (landingC K1 [0] q I W G R ltac:(unfold lval;change (hv [0]) with 0%Z;lia))
   as (X & Ne & L & E & H & T).
 unfold lval in H. change (hv [0]) with 0%Z in H.
 destruct (bres_spec I) as (_ & _ & Lim).
 assert (Cases:bres I=0 \/ bres I=2) by
   (destruct (bres I) as [|[|[|[|i]]]];cbn in C;try discriminate;lia).
 destruct A as [P Q].
 destruct (even_space p P) as (Y & EY & F & N0).
 assert (EZ:forall x, fzB (S p) x=lin3e107_frzv.fzV Y x) by (intro x;unfold fzB,lin3e107_frzv.fzV;rewrite F;reflexivity).
 apply (fin_stepC K1 [0] I W G KE [0] (S q) (4*I+2)%Z (6*Lp p-3) (fuel q) X
  (fun r=>fzB (S p) ([S0]^^((pad p)+g) *> r)) (fbehind p g)
  (fzBL (S p) ((pad p)+g)) (fbL p g) (fzB_L _ _) (fbehind_L _ _) T ltac:(lia)).
 unfold fuel in *. rewrite p4_eq in *.
 destruct Cases as [C0|C0];rewrite C0 in E,H |- *.
 - destruct (frozen_t1_g0_law_hd p Y ltac:(clear - P;lia) EY (pad p) g N0 0 X ltac:(clear;lia) Ne ltac:(clear - D H P Q;lia)
    ltac:(rewrite L;(clear - B D H J;lia)) ltac:(rewrite L;(clear - U;lia)))
    as (h & Z & m & c & Bh & _ok & Id & Len & Eq & Cost & Run).
   rewrite L in Len,Cost.
   assert (h=0). { apply (proj1 (head_of Z h _ _ok Id Bh eq_refl)). lia. } subst h.
   exists Z,m,c. split;[intro X0;rewrite X0 in Len;cbn in Len;lia|].
   split;[exact Len|]. split;[reflexivity|]. split;[lia|]. split;[exact Cost|].
   intros l n r. cbv beta. rewrite EZ. exact (Run l n r).
 - destruct (frozen_t1_g2_law_hd p Y ltac:(clear - P;lia) EY (pad p) g N0 0 X ltac:(clear;lia) Ne ltac:(clear - D H P Q;lia)
    ltac:(rewrite L;(clear - B D H J;lia)) ltac:(rewrite L;(clear - U;lia)))
    as (h & Z & m & c & Bh & _ok & Id & Len & Eq & Cost & Run).
   rewrite L in Len,Cost.
   assert (h=0). { apply (proj1 (head_of Z h _ _ok Id Bh eq_refl)). lia. } subst h.
   exists Z,m,c. split;[intro X0;rewrite X0 in Len;cbn in Len;lia|].
   split;[exact Len|]. split;[reflexivity|]. split;[(clear - E Eq P Q;lia)|]. split;[exact Cost|].
   intros l n r. cbv beta. rewrite EZ. exact (Run l n r).
Qed.
End lin3e292_even.

Module lin3e292_odd.
Import lin3r_rules lin3k_phi lin3e51_wakef lin3e82_word lin3e93_frz lin3e98_frz0 lin3e107_cfold lin3e131_frzt1 lin3e107_frzt lin3e233_word
 lin3e233_middle lin3e292_room lin3e292_space lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition odd_wake q p I : sst :=
 (K1,[],S q,((-2*I-34+8*p4 q)%Z-Z.of_nat (6*Lp (S p)-6))%Z).
Theorem odd_contact q p I g : separation q p -> lin3e233_middle.middle q I ->
 Nat.even (bres I)=false ->
 forall W G, Rep (firstOdd q I) W G -> forall l n r, exists W' G' n',
 Rep (odd_wake q p I) W' G' /\
 cfgS (firstOdd q I) W l n ([S0]^^(N.to_nat G) *> fzB (S p) ([S0]^^((Nfz (S p))+g) *> r)) -[tm]->*
 cfgS (odd_wake q p I) W' l n' ([S0]^^(N.to_nat G') *> fbehind (S p) g r) /\
 n'+clS (odd_wake q p I) W'+N.to_nat G'+length (fbL (S p) g)=
 n+clS (firstOdd q I) W+N.to_nat G+length (fzBL (S p) ((Nfz (S p))+g)).
Proof.
 intros A M C W G R.
 destruct (fuel_bounds _ _ _ A M) as (U & V & D & B & J).
 destruct (landingC K1 [0] q I W G R ltac:(unfold lval;change (hv [0]) with 0%Z;lia))
   as (X & Ne & L & E & H & T).
 unfold lval in H. change (hv [0]) with 0%Z in H.
 destruct (bres_spec I) as (_ & _ & Lim).
 assert (Cases:bres I=1 \/ bres I=3) by
   (destruct (bres I) as [|[|[|[|i]]]];cbn in C;try discriminate;lia).
 destruct A as [P Q].
 apply (fin_stepC K1 [0] I W G K1 [] (S q) (-2*I-34+8*p4 q)%Z (6*Lp (S p)-6) (light q) X
  (fun r=>fzB (S p) ([S0]^^((Nfz (S p))+g) *> r)) (fbehind (S p) g)
  (fzBL (S p) ((Nfz (S p))+g)) (fbL (S p) g) (fzB_L _ _) (fbehind_L _ _) T ltac:(lia)).
 unfold light in *. rewrite p4_eq in *.
 destruct Cases as [C0|C0];rewrite C0 in E,H |- *.
 - destruct (frozen_t1_g1_law_hd (S p) ltac:(clear - P;lia) (Nfz (S p)) g (frz_room0 _) 0 X ltac:(clear;lia) ltac:(clear - H J P Q;lia)
    ltac:(rewrite L;(clear - B H P Q;lia)) ltac:(rewrite L;(clear - V;lia)))
    as (Z & m & c & _ok & Id & Len & Eq & Cost & Run).
   rewrite ?L in Len,Cost,Eq.
   exists Z,m,c. split;[intro X0;rewrite X0 in Len;cbn in Len;lia|].
   split;[exact Len|]. split;[reflexivity|]. split;[lia|]. split;[exact Cost|].
   exact Run.
 - destruct (frozen_t1_g3_law_hd (S p) ltac:(lia) (Nfz (S p)) g (frz_room0 _) 0 X ltac:(lia) ltac:(lia)
    ltac:(rewrite L;lia) ltac:(rewrite L;lia))
    as (Z & m & c & _ok & Id & Len & Eq & Cost & Run).
   rewrite ?L in Len,Cost,Eq.
   exists Z,m,c. split;[intro X0;rewrite X0 in Len;cbn in Len;(clear - Len P Q;lia)|].
   split;[exact Len|]. split;[reflexivity|]. split;[lia|]. split;[exact Cost|].
   exact Run.
Qed.
End lin3e292_odd.

Module lin3e292_sweep.
Import lin3k_phi lin3b1_jump lin3e51_wakef lin3e98_frz0 lin3e107_cfold lin3e233_word lin3e233_middle lin3e292_room lin3e292_space lin3e292_odd
 lin3e292_even lin3e292_train lin3e292_end lin3e292_choose lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition initial_pad (o:bool) p := if o then Nfz (S p) else pad p.
Definition trailing o q p := initial_pad o p+waitDb (heightAt o q p).
Definition totalLen o q p := 8*Lp (widthAt o p)+4*p+22+waitDb (heightAt o q p).
Lemma exact_length o q p : 20<=p ->
 length (fzBL (S p) (trailing o q p))=totalLen o q p.
Proof.
 intro P. unfold trailing,totalLen,fzBL. rewrite !length_app,flat_len,!lpow_length.
 destruct o;cbn [initial_pad widthAt].
 - pose proof (frz_room0 (S p)) as H. cbn [rl rtl length] in H |- *. lia.
 - destruct (even_space p P) as (Y & _ & E & H).
   rewrite E. cbn [rl rtl length] in H |- *. lia.
Qed.
Definition frozenTape o q p (r:side) := fzB (S p) ([S0]^^(trailing o q p) *> r).
Theorem sweep_direct q p I :
 let o:=parity I in
 separation q p -> lin3e233_middle.middle q I ->
 StepOKC (firstOdd q I) (frozenTape o q p) (totalLen o q p) (resultDb o q p I) /\
 (12*Z.of_nat (sizeAt o q p)<=score o q p I)%Z.
Proof.
 intros o A M. destruct (after_contact o q p I A M) as (T & B).
 split;[|exact B].
 intros W G R l n r.
 rewrite <-(exact_length o q p (proj1 A)).
 unfold frozenTape,trailing. subst o;unfold parity in *.
 destruct (Nat.even (bres I)) eqn:C.
 - destruct (even_contact q p I (waitDb (heightAt false q p)) A M C W G R l n r)
     as (X & U & m & H & P & E).
   destruct (T X U H l m r) as (Y & V & j & J & Run & F).
   exists Y,V,j. split;[exact J|]. split;[exact (evstep_trans _ _ _ _ P Run)|].
   cbn [negb widthAt initial_pad] in *. change (lane false (S q) (creditAt false q p I)) with
     (even_wake q p I) in F. lia.
 - destruct (odd_contact q p I (waitDb (heightAt true q p)) A M C W G R l n r)
     as (X & U & m & H & P & E).
   destruct (T X U H l m r) as (Y & V & j & J & Run & F).
   exists Y,V,j. split;[exact J|]. split;[exact (evstep_trans _ _ _ _ P Run)|].
   cbn [negb widthAt initial_pad] in *. change (lane true (S q) (creditAt true q p I)) with
     (odd_wake q p I) in F. lia.
Qed.
End lin3e292_sweep.

Module lin3e292_return.
Import lin3e213_train lin3e233_word lin3e233_middle lin3e77_real lin3e292_room lin3e292_end lin3e136_fs lin3e292_choose lin3m2_ahalf lin3e292_sweep
 lin3e13_turn lin3e242_fall lin3r_rules lin3r_round lin3k_phi lin3e107_cfold lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition backValue (o:bool) q p I B :=
 let e:=sizeAt o q p in
 (Z.of_nat (B+totalLen o q p)+score o q p I-4*Z.of_nat e+
   (if o then 1 else p4 (S e)-4))%Z.
Definition backState (o:bool) e (l:side) a :=
 if o then l {{C}}> [S1] *> [S0]^^a *> lin3e52_even.fzV e 0inf
 else exit4 e l a 0 0inf.
Lemma bare_tape o q p :
 frozenTape o q p 0inf=WOv (S (S p)) *> 0inf.
Proof.
 unfold frozenTape. rewrite zinf,WOv_fzB by lia. reflexivity.
Qed.
Local Opaque p4 score totalLen.
Theorem direct_return q p I W G l n :
 let o:=parity I in let e:=sizeAt o q p in
 separation q p -> lin3e233_middle.middle q I -> Rep (firstOdd q I) W G ->
 exists a, 2<=a /\ Z.of_nat a=backValue o q p I (n+clS (firstOdd q I) W+N.to_nat G) /\
 cfgS (firstOdd q I) W l n ([S0]^^(N.to_nat G) *> WOv (S (S p)) *> 0inf) -[tm]->+
 backState o e l a.
Proof.
 intros o e A M R.
 assert (Q:2<=e) by (unfold e,sizeAt,extent,heightAt,widthAt;destruct o;destruct A;lia).
 destruct (sweep_direct q p I A M) as (S0a & H). fold o e in S0a,H.
 rewrite <-(bare_tape o q p).
 unfold backValue. fold e.
 destruct o.
 - destruct (freeze_V_blank _ _ _ e (score true q p I) Q S0a H W G R l [] n)
    as (a & Run & Eq).
   exists (S a). split;[lia|]. split;[lia|].
   unfold lin3w_wipe.CHr in Run. change (rs (repeat Tp a) _) with
     (rs (tl0 (repeat Tp (S a))) (lin3e52_even.fzV e 0inf)) in Run.
   rewrite rs_tl0_rep in Run. exact Run.
 - assert (U: (0<=p4 (S e))%Z) by (pose proof (four_pos (S e));lia).
   destruct (death_1_blank _ _ _ e (score false q p I) Q 0 S0a ltac:(lia) W G R l n)
     as (a & Run & Eq).
   exists a. split;[lia|]. split;[lia|].
   replace (6*Lp (e-1)+2) with (2+6*Lp (e-1)) in Run by lia. exact Run.
Qed.
End lin3e292_return.

Module lin3e297_train.
Import lin3e213_train lin3e214_end lin3e216_room lin3e38_lvk lin3e233_middle lin3e292_room lin3e292_end lin3e292_choose lin3e292_sweep lin3e292_return
 lin3e136_gap lin3e116_abs lin3e93_sweep.
Local Open Scope Z_scope.
Lemma train_ceiling o q p I :
 separation q p -> lin3e233_middle.middle q I ->
 trv (widthAt o p) (creditAt o q p I)<=48*p4 (p+q).
Proof.
 intros A B. pose proof (four_pos q) as F. pose proof (four_pos p) as T.
 assert (H:creditAt o q p I+2<=12*p4 q).
 { destruct B. unfold creditAt. destruct o;lia. }
 pose proof (trv_formula (widthAt o p) (creditAt o q p I)) as E.
 pose proof (four_pos (widthAt o p)) as W.
 pose proof (Z.mul_le_mono_nonneg_l _ _ _ (Z.lt_le_incl _ _ W) H) as U.
 rewrite p4plus. unfold widthAt in *. destruct o;try rewrite fourS in *;nia.
Qed.
Local Opaque p4.
Theorem back_ceiling o q p I B :
 separation q p -> lin3e233_middle.middle q I -> Z.of_nat B<=8*p4 q ->
 backValue o q p I B<=8192*p4 (p+q).
Proof.
 intros A M H. pose proof (train_ceiling o _ _ _ A M) as T.
 pose proof (compare_p4 q (p+q) ltac:(lia)) as C.
 pose proof (compare_p4 p (p+q) ltac:(lia)) as D.
 pose proof (p4_Lp p) as E. pose proof (p4_Lp (S p)) as F. rewrite fourS in E. rewrite !fourS in F.
 destruct A as [L G]. pose proof (lin3e38_lvk.p4_lin p ltac:(lia)) as X. rewrite <-p4_eq in X.
 unfold backValue,score,sizeAt,totalLen,exitValue,heightAt,extent,widthAt in *.
 destruct o;cbv iota;rewrite !Nat2Z.inj_add;try lia.
 replace (S (2+(p+S q))) with (S (S (S (S (p+q))))) by lia.
 rewrite !fourS. lia.
Qed.
End lin3e297_train.

Module lin3e348_band.
Import lin3e213_train lin3e214_end lin3e216_room lin3e38_lvk lin3e233_middle lin3e292_room lin3e292_end lin3e292_choose lin3e292_sweep lin3e292_return
 lin3e136_gap lin3e116_abs lin3e93_sweep.
Local Open Scope Z_scope.
Lemma short_ceiling q p I :
 separation q p -> lin3e233_middle.middle q I ->
 trv p (creditAt false q p I)<=10*p4 (p+q).
Proof.
 intros A B. pose proof (four_pos p) as F.
 assert (D:4<=p4 q) by (exact (compare_p4 1 q ltac:(destruct A;lia))).
 assert (H:creditAt false q p I+2<=10*p4 q).
 { destruct B. cbn [creditAt]. lia. }
 pose proof (trv_formula p (creditAt false q p I)).
 pose proof (Z.mul_le_mono_nonneg_l _ _ _ (Z.lt_le_incl _ _ F) H) as U.
 rewrite p4plus. nia.
Qed.
Local Opaque p4.
Lemma short_band q p I B :
 separation q p -> lin3e233_middle.middle q I -> Z.of_nat B<=8*p4 q ->
 268*p4 (p+q)<=backValue false q p I B<=460*p4 (p+q).
Proof.
 intros A M H. pose proof (short_ceiling _ _ _ A M) as U.
 destruct (train_ready false _ _ _ A M) as (K & G & _).
 pose proof (proj2 (train_lower _ _ _ K G)) as T.
 change (p4 (p+S q)<=4*trv p (creditAt false q p I)) in T.
 rewrite Nat.add_succ_r,fourS in T.
 pose proof (compare_p4 q (p+q) ltac:(lia)) as C.
 pose proof (compare_p4 p (p+q) ltac:(lia)) as D.
 pose proof (p4_Lp p) as E. rewrite fourS in E.
 destruct A as [L J].
 pose proof (lin3e38_lvk.p4_lin (p+q) ltac:(lia)) as X. rewrite <-p4_eq in X.
 unfold backValue,score,sizeAt,totalLen,exitValue,heightAt,extent,widthAt.
 cbv iota. rewrite !Nat2Z.inj_add.
 replace (S (2+(p+S q))) with (S (S (S (S (p+q))))) by lia.
 rewrite !fourS. lia.
Qed.
Lemma short_mod q p I B :
 (backValue false q p I B-2) mod 4=Z.of_nat B mod 4.
Proof.
 unfold backValue,score,sizeAt,totalLen,exitValue,heightAt,extent,widthAt.
 cbv iota. rewrite fourS. lia.
Qed.
End lin3e348_band.
