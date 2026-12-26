From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e116_abs lin3e213_train lin3e214_end lin3e233_middle lin3e292_choose lin3e292_train lin3e402_end lin3e402_finish lin3e402_gate lin3e624_price lin3e624_run lin3e133_foldv lin3e133_vlife lin3e136_fs lin3e233_word lin3e292_even lin3e292_odd lin3e51_wake lin3e52_even lin3e624_vpaid lin3e624_vsend lin3e107_cfold lin3e190_merge lin3e126_dv lin3e126_foldz lin3e194_cut lin3e246_phase lin3e276_enter lin3e292_account lin3e292_price lin3e621_exit lin3e628_space lin3e628_lane lin3e628_wakev lin3e628_bound.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3e17_val lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem wide_v_finish o q p I W G l n :
 let w:=widthAt o p in let y:=heightAt o q p in let t:=vBill o q p I in
 let s:=lane o y t in
 wide_separation q p -> lin3e233_middle.middle q I -> Rep s W G ->
 exists dst, cfgS s W l n ([S0]^^(N.to_nat G) *> Dv *> 0inf) -[tm]->+ dst /\
 outcome o y t l (n+clS s W+N.to_nat G) dst.
Proof.
 intros w y t s A M R. unfold s in R |- *.
 destruct (wide_v_bill o q p I A M) as (Low & High). fold w y t in Low,High.
 assert (P:20<=w /\ q<=3*w /\ w+5<=q) by (unfold w,widthAt;destruct A;destruct o;lia).
 pose proof (scale_square w ltac:(lia)) as SQ.
 assert (H:y=w+S q) by reflexivity.
 assert (M0:bres t=2).
 { unfold t,vBill. fold w. destruct w;[lia|apply bres_trv]. }
 set (g:=Z.to_N (2*p4 w)).
 assert (Z0:(Z.of_nat y<=4*Z.of_nat w+1)%Z) by lia.
 assert (Eq:Z.of_N g=(2*p4 w)%Z) by (unfold g;pose proof (four_pos w);lia).
 unfold lane,tag,headAt in R |- *. unfold vLimit in High.
 pose proof (four_pos y).
 destruct o.
 - destruct (one_gate y t g ltac:(lia) ltac:(unfold mdvZ;nia) M0 ltac:(lia) ltac:(lia)) as (Test & Bound).
   destruct (end_one y t g W G l n Test Bound ltac:(lia) R) as (X & Run & Price).
   eexists. split;[exact Run|]. exists X. exact (conj eq_refl Price).
 - destruct (even_gate y t g ltac:(lia) ltac:(unfold mdeZ;nia) M0 ltac:(lia) ltac:(lia)) as (Test & Bound).
   destruct (end_even y t g W G l n Test Bound R) as (X & Run & Price).
   eexists. split;[exact Run|]. exists X. exact (conj eq_refl Price).
Qed.
Lemma wide_v_wake q p I W G l n :
 let o:=parity I in let w:=widthAt o p in let s:=lane o (S q) (creditAt o q p I) in
 wide_separation q p -> lin3e233_middle.middle q I -> Rep (firstOdd q I) W G ->
 exists X U m, Rep s X U /\
 cfgS (firstOdd q I) W l n ([S0]^^(N.to_nat G) *> lin3e52_even.fzV (S (S p)) 0inf) -[tm]->*
 cfgS s X l m ([S0]^^(N.to_nat U) *> trainR (dts w) (Dv *> 0inf)) /\
 m+clS s X+N.to_nat U+tlenN (dtsN w)+10=n+clS (firstOdd q I) W+N.to_nat G+vSize o p.
Proof.
 intros o w s A M R. unfold w,s,vSize,o,parity.
 destruct (Nat.even (bres I)) eqn:E.
 - destruct (wide_even_contactV q p I 0 A M E W G R l n 0inf) as (X & U & m & P & Run & Eq).
   unfold fbehindV in Run. rewrite !zinf in Run. rewrite fbVL_len in Eq.
   exists X,U,m. split;[exact P|]. split;[exact Run|].
   change (m+clS (even_wake q p I) X+N.to_nat U+tlenN (dtsN p)+10=
     n+clS (firstOdd q I) W+N.to_nat G+(8*Lp p+4*p+18)). lia.
 - destruct (wide_odd_contactV q p I 0 A M E W G R l n 0inf) as (X & U & m & P & Run & Eq).
   unfold fbehindV in Run. rewrite !zinf in Run. rewrite fbVL_len in Eq.
   exists X,U,m. split;[exact P|]. split;[exact Run|].
   change (m+clS (odd_wake q p I) X+N.to_nat U+tlenN (dtsN (S p))+10=
     n+clS (firstOdd q I) W+N.to_nat G+(8*Lp (S p)+4*p+18)). lia.
Qed.
Theorem wide_v_sweep q p I W G l n :
 let o:=parity I in let s:=firstOdd q I in
 wide_separation q p -> lin3e233_middle.middle q I -> Rep s W G ->
 exists dst,cfgS s W l n ([S0]^^(N.to_nat G) *> lin3e52_even.fzV (S (S p)) 0inf) -[tm]->+ dst /\
 outcome o (heightAt o q p) (vBill o q p I) l (n+clS s W+N.to_nat G+vSize o p-10) dst.
Proof.
 intros o s A M R.
 destruct (wide_v_wake _ _ _ _ _ l n A M R) as (X & U & m & P & Run & Eq).
 destruct (wide_train_ready o _ _ _ A M) as (H & L & B).
 pose proof (vtrainC_ok _ _ _ (wide_train_after o _ _ _ H L B)) as T. rewrite dts_dtsN in T.
 destruct (T X U P l m (Dv *> 0inf)) as (Z & V & j & J & Move & Cost).
 destruct (wide_v_finish o q p I Z V l j A M J) as (dst & Path & Out).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ (evstep_trans _ _ _ _ Run Move) Path)|].
 unfold vBill,heightAt in Out. rewrite Cost in Out. fold o s in Eq.
 replace (n+clS s W+N.to_nat G+vSize o p-10) with
   (m+clS (lane o (S q) (creditAt o q p I)) X+N.to_nat U+tlenN (dtsN (widthAt o p))) by lia.
 exact Out.
Qed.
Lemma wide_v_large o q p I B :
 let y:=heightAt o q p in let t:=vBill o q p I in
 wide_separation q p -> lin3e233_middle.middle q I ->
 (p4 y<=vAmount o y t B)%Z.
Proof.
 intros y t A M. destruct (wide_v_bill o q p I A M) as (_ & T). fold t y in T.
 pose proof (four_pos (widthAt o p)).
 assert (Y:10<=y) by (unfold y,heightAt,widthAt;destruct A;destruct o;lia).
 pose proof (scale_square y Y).
 unfold vAmount,oneEnd,evenEnd. rewrite !fourS.
 change (tlen tE) with 0. unfold vLimit in T. destruct o;nia.
Qed.
Theorem wide_send_V P x g G s m p l c :
 let q:=S (Pnx P) in let I:=reading P x g G in let o:=parity I in
 let v:=vReturn q p I (weight P x g G) in let y:=heightAt o q p in
 wide_separation q p -> measured_child P x g s m ->
 stoppedOdd q (lin3e52_even.fzV (S (S p)) 0inf) c l s m G ->
 (p4 y<=Z.of_nat v)%Z /\
 exists dst,c -[tm]->+ dst /\ exitForm l v (vTail o y) dst.
Proof.
 intros q I o v y A M (Hit & Band & ->).
 set (F:=FO q t1) in *. set (U:=offset F s (N.to_nat G)) in *.
 set (j:=stopAt F U) in *. set (h:=remGap F U) in *.
 set (B:=mass F s (N.to_nat m) (N.to_nat G)) in *.
 destruct (odd_cells q j h s G ltac:(destruct A;lia) Hit Band) as (W & R & E & D).
 rewrite D. set (I0:=atOdd q s G) in *.
 destruct (wide_v_sweep q p I0 W (N.of_nat h) l (B-(cellsFN F j+h)) A Band R)
    as (dst & Run & Out).
 rewrite Nat2N.id in Run,Out. fold F in E. rewrite E in Out.
 assert (C:cellsFN F j+h<=B) by exact (no_truncation q s G m (proj1 M)).
 replace (B-(cellsFN F j+h)+cellsFN F j+h) with B in Out by lia.
 destruct (read_child P x g G s m M) as (L & J). fold I q I0 F B in L,J.
 unfold y,v,o,vReturn. rewrite L,J.
 pose proof (wide_v_large (parity I0) q p I0 (B+vSize (parity I0) p-10) A Band) as Low.
 pose proof (four_pos (heightAt (parity I0) q p)).
 split;[lia|]. exists dst. split;[exact Run|]. exact (v_form (parity I0) (heightAt (parity I0) q p) (vBill (parity I0) q p I0) (B+vSize (parity I0) p-10) l dst ltac:(lia) Out).
Qed.
