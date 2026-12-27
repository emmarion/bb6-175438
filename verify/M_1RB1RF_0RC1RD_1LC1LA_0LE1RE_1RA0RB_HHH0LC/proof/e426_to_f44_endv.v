(* 19 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure c1_to_e25_sim c2_to_c9_glue c3_to_d28_climb d0_to_e12_ret d28_to_d44_partial e101_to_e121_lev
 e106_to_e194_cut e110_to_h08_path e111_to_e612_bound e126_to_e402_gate e12_to_e17_bval e131_to_e197_turn e131_to_f44_vnil e138_to_e758_atom
 e17_to_f74_low e184_to_e227_upper e197_to_e213_contact e213_to_e220_choice e224_to_e483_uniform e229_to_e233_mark e229_to_e302_slope e22_to_e55_even
 e232_to_e493_land e234_to_h08_back e235_to_e538_residue e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e249_end_to_fall e252_to_e391_range
 e27_to_e38_up e292_account_to_send e292_to_e348_band e292_to_e624_price e293_to_e347_tail e39_to_w08_pow e409_to_h50_bridge e491_to_e706_join
 e51_to_e111_item e52_to_e53_q3 e54_to_e59_chain e74_to_e196_spill e77_to_perf_ta e84_to_zq_form e93_to_e612_life m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e426_rows.
Import lin3b2_rle lin3e279_rows lin3e366_train lin3m2_ahalf lin3e93_sweep.
Definition bare_size ds h := sizeD (child_size ds) (h-2).
Definition installed_bare ds h v R :=
 let f:=bare_size ds h in
 WOv f *> 0inf=den R 0inf /\ (2<=v)%N /\ (p4 f<=4*Z.of_N (v-2))%Z.
End lin3e426_rows.

Module lin3e428_rows.
Import lin3e233_mark lin3e277_rows lin3e258_forecast lin3e41_tow lin3e230_cost lin3r_rules lin3b2_rle lin3c3_marker lin3e257_budget lin3e20_asc
 lin3e9_inv lin3e279_rows lin3e20_zone lin3e9_ret lin3c9_glue lin3e223_place lin3e280_gap lin3e25_body lin3e197_span lin3e292_price lin3m2_ahalf
 lin3e426_rows lin3e428_train lin3e422_light lin3e93_sweep.
Definition capped_bare ds h v R := installed_bare ds h v R /\ (Z.of_N v<=4*p4 (bare_size ds h))%Z.
Theorem bounded_rebuild ds ss r s n l Rt h c :
 scales3 (child_size ds) (h-2) ->
 mk6 *> lin3e197_span.behind h 0 0inf=den Rt 0inf ->
 light_rows ds ss r -> stopped_rows ds ss r s n l Rt c ->
 exists R Bs v, capped_bare ds h v R /\ ge2 Bs /\
 c -[tm]->+ Walk l Bs v R /\
 gapsR Bs ([S0]^^(N.to_nat (v-2)) *> den R 0inf)=
   [S0]^^(N.to_nat (bigToken s n-2)) *> den (rebuild ds ss r v R) 0inf.
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l H E Light T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] u];try contradiction.
 destruct T as (Bs & a & m & X & Y & Z0 & T).
 destruct t as [|f t].
 - destruct T as (-> & T). rewrite <-E in T.
   pose proof (proj2 (read_child _ _ _ (Z.to_N (thirdGap (dP d) gf)) _ _ Z0)) as W.
   unfold light_rows,light in Light. cbn [brief] in Light. rewrite W in Light.
   destruct (bounded_train (S (Pnx (dP d))) h c _ _ _ _ H (proj1 Z0) Light T) as (v & Low & Price & Max & Path).
   assert (F:Fin (WOv (bare_size [d] h) *> 0inf)).
   { apply Fin_app. exists (@nil run). reflexivity. }
   destruct F as (R & F).
   exists R,Bs,v. split;[exact (conj (conj F (conj Low Price)) Max)|].
   split;[exact Y|]. split;[unfold Walk;rewrite <-F;exact Path|].
   exact (restore_row _ _ _ _ _ _ v R X).
 - destruct u as [|z zs];[contradiction|].
   destruct (IH (z::zs) _ _ _ _ H E Light T)
     as (R & Us & v & F & Ge & Run & Gap).
   exists R,(Us++Bs),v. split;[exact F|]. split;[apply Forall_app;exact (conj Ge Y)|]. split.
   + unfold Walk. rewrite btoks_app,ls_app. exact Run.
   + rewrite lin3e9_ret.gapsR_app,Gap,(child_coin d r rs G g gf a m Z0).
     exact (restore_row _ _ _ _ _ _ (coin d r (rs,G,Some g,Some gf))
       (rebuild (f::t) (z::zs) (forecast d r (brief (rs,G,Some g,Some gf))) v R) X).
Qed.
End lin3e428_rows.

Module lin3e624_vpaid.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3c3_marker lin3e51_wakef lin3e213_train lin3e214_end lin3e233_middle lin3e292_room
 lin3e292_choose lin3e402_gate lin3e402_end lin3e402_finish lin3e409_rows lin3e624_price lin3e621_exit lin3e197_span lin3e25_body lin3e59_chain
 lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition vTail (o:bool) y :=
 if o then mk6 *> lin3e197_span.behind (S y) 0 0inf
 else fzB (S y) 0inf.
Definition vAmount (o:bool) y t B :=
 (Z.of_nat (B+10)+(if o then oneEnd y t+p4 (S (S y))-4*Z.of_nat (S y)-6
 else evenEnd y t-4*Z.of_nat (S (S y))-5-Z.of_nat (tlen tE)))%Z.
Lemma v_large o q p I B :
 let y:=heightAt o q p in let t:=vBill o q p I in
 separation q p -> lin3e233_middle.middle q I ->
 (p4 y<=vAmount o y t B)%Z.
Proof.
 intros y t A M. destruct (v_bill o q p I A M) as (_ & T). fold t y in T.
 pose proof (four_pos (widthAt o p)).
 assert (Y:10<=y) by (unfold y,heightAt,widthAt;destruct A;destruct o;lia).
 pose proof (scale_square y Y).
 unfold vAmount,oneEnd,evenEnd. rewrite !fourS.
 change (tlen tE) with 0. unfold vLimit in T. destruct o;nia.
Qed.
Lemma v_form o y t B l dst :
 (1<=vAmount o y t B)%Z -> outcome o y t l B dst ->
 let v:=Z.to_nat (vAmount o y t B) in
 exitForm l v (vTail o y) dst.
Proof.
 intros L (X & U) v. unfold v,vAmount. destruct o; destruct U as [-> E].
 - left. eexists. split;[reflexivity|]. unfold died,lin3w_wipe.CHr,lin3e197_span.behind.
   unfold vAmount in L. cbv iota in L.
   match goal with |- context[Z.to_nat ?a + 2] => replace (Z.to_nat a+2) with X by lia end.
   replace (S y-1) with y by lia. replace (6*Lp y+2) with (S (S (6*Lp y))) by lia. reflexivity.
 - right. unfold frozen. unfold vAmount in L. cbv iota in L.
   match goal with |- context[S (Z.to_nat ?a)] => replace (S (Z.to_nat a)) with X by lia end.
   reflexivity.
Qed.
Lemma v_finite o y : Fin (vTail o y).
Proof.
 destruct o;[apply finite_after|apply lin3e59_chain.Fin_fzB;exists (@nil run);reflexivity].
Qed.
End lin3e624_vpaid.

Module lin3e626_kind.
Import lin3c3_marker lin3m2_ahalf lin3e292_choose lin3e292_end lin3e197_span lin3e293_walk lin3e624_vpaid lin3e605_split lin3e612_all lin3e366_train
 lin3e77_real lin3e476_step lin3e51_wakef lin3e93_sweep.
Section Far. Context {ic:lin3e476_step.Far}.
Inductive suffixKind := Swept (one:bool) | DeathTrain | PlainB | FrozenV.
Definition suffix (s:suffixKind) p :=
 match s with
 | Swept one => right_at one p
 | DeathTrain => mk6 *> lin3e197_span.behind (S (S p)) 0 0inf
 | PlainB => fzB (S p) 0inf
 | FrozenV => lin3e52_even.fzV (S (S p)) 0inf
 end.
Definition nextKind s rho :=
 match s with
 | Swept one => if (if ic then one else false) then (if Nat.eqb rho 1 then FrozenV else DeathTrain) else
                 if Nat.eqb rho (if one then 0 else 1) then DeathTrain
                 else if one then FrozenV else PlainB
 | DeathTrain => PlainB
 | PlainB => if Nat.even rho then DeathTrain else FrozenV
 | FrozenV => if Nat.even rho then PlainB else DeathTrain
 end.
Definition nextSize s p q rho :=
 let o:=negb (Nat.even rho) in
 match s with
 | Swept one =>
    let w:=farSize one p in
    if (if ic then one else false) then (if Nat.eqb rho 1 then S (w+S q) else w+S q) else
    if Nat.eqb rho (if one then 0 else 1) then w+q
    else if one then S ((if Nat.eqb rho 1 then p-2 else p-1)+q)
    else S (w+q)
 | DeathTrain => sizeD q p-2
 | PlainB => sizeAt o q p-2
 | FrozenV => if o then heightAt o q p-1 else heightAt o q p
 end.
Definition payBand p q v :=
 (p4 (p+q)<=Z.of_nat v<=8192*p4 (p+q))%Z.
Lemma swept_transition one p q rho :
 snd (exitRear one p q rho)=
 suffix (nextKind (Swept one) rho) (nextSize (Swept one) p q rho).
Proof.
 unfold exitRear,nextKind,nextSize. destruct (if ic then one else false) eqn:E.
 - destruct ic,one;try discriminate E. unfold lin3h102_rows.iceRear,farSize. cbv zeta. destruct (Nat.eqb rho 1);reflexivity.
 - rewrite Nat.add_succ_r. destruct (Nat.eqb rho (if one then 0 else 1));[reflexivity|]. destruct one;reflexivity.
Qed.
Lemma train_transition p q rho :
 WOv (sizeD q p) *> 0inf=suffix (nextKind DeathTrain rho) (nextSize DeathTrain p q rho).
Proof.
 cbn [suffix nextKind nextSize]. set (u:=sizeD q p).
 assert (H:2<=u) by (unfold u,sizeD;lia).
 replace u with (S (S (u-2))) at 1 by lia. apply WOv_fzB. lia.
Qed.
Lemma B_transition p q rho :
 let o:=negb (Nat.even rho) in
 afterWord o (sizeAt o q p)=suffix (nextKind PlainB rho) (nextSize PlainB p q rho).
Proof.
 unfold nextKind,nextSize. destruct (Nat.even rho);cbn [negb suffix afterWord];
  match goal with |- context[sizeAt ?o q p]=> replace (S (S (sizeAt o q p-2))) with (sizeAt o q p) by (unfold sizeAt,extent;lia) end;reflexivity.
Qed.
Lemma V_transition p q rho :
 let o:=negb (Nat.even rho) in
 vTail o (heightAt o q p)=suffix (nextKind FrozenV rho) (nextSize FrozenV p q rho).
Proof.
 unfold nextKind,nextSize. destruct (Nat.even rho);[reflexivity|].
 cbn [negb suffix vTail].
 replace (S (S (heightAt true q p-1))) with (S (heightAt true q p)) by (unfold heightAt;lia).
 reflexivity.
Qed.
End Far.
End lin3e626_kind.

Module lin3e630_loss.
Import Individual62 lin3e213_train lin3e214_end lin3e227_upper lin3e230_cost lin3e230_tight lin3e288_reserve lin3e297_threshold lin3e34_tr
 lin3e42_fast lin3e9_inv lin3e9_unit lin3e216_room lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma strict_loss P G a b :
 RegA P -> 0<Z.of_N G -> 0<=a -> 4*a<=4^Z.of_nat P -> 0<=b -> 4*b<=4^Z.of_nat P ->
 Z.of_N G-4096*p4 (P+P)<=thirdGap P (save P G a b)<Z.of_N G.
Proof.
 intros R G0 A Y B U. destruct (cost_child P R) as (_ & I0 & C).
 pose proof (cost_merge _ _ R U) as M.
 destruct (costs_positive P (proj1 R)) as [K T].
 pose proof (merge_floor _ _ R B) as V.
 pose proof (four_pos (P+P)) as Pos.
 rewrite <-p4_eq in Y. pose proof (compare_p4 P (P+P) ltac:(lia)) as W.
 rewrite p4plus in V,Pos,W |- *.
 unfold thirdGap,save,hold,gz. cbv zeta. unfold MRof in M,V.
 match goal with |- context [Z.of_N (Z.to_N ?z)] => pose proof (no_loss z) end.
 pose proof (no_loss (Z.of_N G-4+4*a-KR P-tollL P)).
 lia.
Qed.
End lin3e630_loss.

Module lin3e628_ratio.
Import Individual62 lin3e20_zone lin3e233_train lin3e366_train lin3e292_choose lin3e292_end lin3e626_kind.
Section Far. Context {ic:lin3e476_step.Far}.
Definition slack s :=
 match s with FrozenV=>6 | PlainB=>4 | _=>2 end.
Definition stableSize s p q :=
 (match s with Swept _=>False | _=>True end) /\
 20<=p /\ p+6<=q /\ q+slack s<=3*p.
Definition growChild q := 4*q+5.
Theorem size_closed s p q rho :
 stableSize s p q ->
 stableSize (nextKind s rho) (nextSize s p q rho) (growChild q).
Proof.
 unfold stableSize,growChild. destruct s;[tauto| | |];
 destruct (Nat.even rho) eqn:E;unfold nextKind,nextSize;rewrite ?E;
 cbn [negb slack]; unfold sizeAt,extent,heightAt,widthAt,sizeD,z3;cbv iota;intuition lia.
Qed.
End Far.
End lin3e628_ratio.

Module lin3e624_even.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e82_word lin3e107_cfold lin3e107_frzv lin3e233_word lin3e233_middle lin3e292_room
 lin3e292_space lin3e292_even lin3e133_vlife lin3e133_vcell lin3e133_foldv lin3b1_jump lin3e107_cons lin3s3_vdesc lin3e52_even lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition vPairL p Y x : list sym :=
 [S1]^^7 ++ flat (T1::T0::T1::Y) ++ tc (vT2 p) ++ [S0]^^x.
Lemma vPair_L p Y x r : fzW2 p Y ([S0]^^x *> r) = vPairL p Y x *> r.
Proof. unfold fzW2,lin3e107_frzv.fzV,vPairL. rewrite rs_flat,!Str_app_assoc. reflexivity. Qed.
Lemma vPair_len p Y g : 2<=p -> Tp::T1::Y=XV p (2*Lp p-2) ->
 length (vPairL p Y (NV2 p+g))=8*Lp p+4*p+18+g.
Proof.
 intros P H. unfold vPairL. rewrite !length_app,!len_p1,flat_len.
 pose proof (NV2_closed p P) as E. unfold clV,vT2 in *. rewrite <-H in E.
 unfold tlen in E. cbn [rl rtl] in *. lia.
Qed.
Theorem even_contactV q p I g : separation q p -> lin3e233_middle.middle q I ->
 Nat.even (bres I)=true ->
 forall W G, Rep (firstOdd q I) W G -> forall l n r, exists W' G' n',
 Rep (even_wake q p I) W' G' /\
 cfgS (firstOdd q I) W l n ([S0]^^(N.to_nat G) *> lin3e52_even.fzV (S (S p)) ([S0]^^((NV2 p)+g) *> r)) -[tm]->*
 cfgS (even_wake q p I) W' l n' ([S0]^^(N.to_nat G') *> fbehindV p g r) /\
 n'+clS (even_wake q p I) W'+N.to_nat G'+length (fbVL p g)=
 n+clS (firstOdd q I) W+N.to_nat G+(8*Lp p+4*p+18+g).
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
 destruct (fzV_fzW2 p ltac:(lia)) as (Y & EY & EZ).
 intros l n r. rewrite EZ,<-(vPair_len p Y g ltac:(lia) EY).
 refine (fin_stepC K1 [0] I W G KE [0] (S q) (4*I+2)%Z (6*Lp p-3) (fuel q) X
  (fun r=>fzW2 p Y ([S0]^^((NV2 p)+g) *> r)) (fbehindV p g)
  (vPairL p Y ((NV2 p)+g)) (fbVL p g) (vPair_L _ _ _) (fbehindV_L _ _) T ltac:(lia) _ l n r).
 unfold fuel in *. rewrite p4_eq in *.
 destruct Cases as [C0|C0];rewrite C0 in E,H |- *.
 - destruct (vword_t1_g0_law_hd p Y ltac:(clear - P;lia) EY g 0 X ltac:(clear;lia) Ne ltac:(clear - D H P Q;lia)
    ltac:(rewrite L;(clear - B D H J;lia)) ltac:(rewrite L;(clear - U;lia)))
    as (h & Z & m & c & Bh & _ok & Id & Len & Eq & Cost & Run).
   rewrite L in Len,Cost.
   assert (h=0). { apply (proj1 (head_of Z h _ _ok Id Bh eq_refl)). lia. } subst h.
   exists Z,m,c. split;[intro X0;rewrite X0 in Len;cbn in Len;lia|].
   split;[exact Len|]. split;[reflexivity|]. split;[lia|]. split;[exact Cost|].
   exact Run.
 - destruct (vword_t1_g2_law_hd p Y ltac:(clear - P;lia) EY g 0 X ltac:(clear;lia) Ne ltac:(clear - D H P Q;lia)
    ltac:(rewrite L;(clear - B D H J;lia)) ltac:(rewrite L;(clear - U;lia)))
    as (h & Z & m & c & Bh & _ok & Id & Len & Eq & Cost & Run).
   rewrite L in Len,Cost.
   assert (h=0). { apply (proj1 (head_of Z h _ _ok Id Bh eq_refl)). lia. } subst h.
   exists Z,m,c. split;[intro X0;rewrite X0 in Len;cbn in Len;(clear - Len P Q;lia)|].
   split;[exact Len|]. split;[reflexivity|]. split;[lia|]. split;[exact Cost|].
   exact Run.
Qed.
End lin3e624_even.

Module lin3e624_odd.
Import lin3r_rules lin3k_phi lin3e82_word lin3e107_cfold lin3e233_word lin3e233_middle lin3e292_room lin3e292_space lin3e292_odd lin3e133_vlife
 lin3e133_vcell lin3e133_foldv lin3e52_even lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem odd_contactV q p I g : separation q p -> lin3e233_middle.middle q I ->
 Nat.even (bres I)=false ->
 forall W G, Rep (firstOdd q I) W G -> forall l n r, exists W' G' n',
 Rep (odd_wake q p I) W' G' /\
 cfgS (firstOdd q I) W l n ([S0]^^(N.to_nat G) *> lin3e52_even.fzV (S (S p)) ([S0]^^((NV (S p))+g) *> r)) -[tm]->*
 cfgS (odd_wake q p I) W' l n' ([S0]^^(N.to_nat G') *> fbehindV (S p) g r) /\
 n'+clS (odd_wake q p I) W'+N.to_nat G'+length (fbVL (S p) g)=
 n+clS (firstOdd q I) W+N.to_nat G+(8*Lp (S p)+4*S p+14+g).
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
 destruct (fzV_fzW (S p) ltac:(lia)) as (Y & EY & EZ).
 intros l n r. rewrite EZ,<-(fzWL_len (S p) Y ltac:(lia) EY g).
 refine (fin_stepC K1 [0] I W G K1 [] (S q) (-2*I-34+8*p4 q)%Z (6*Lp (S p)-6) (light q) X
  (fun r=>fzW (S p) Y ([S0]^^((NV (S p))+g) *> r)) (fbehindV (S p) g)
  (fzWL (S p) Y ((NV (S p))+g)) (fbVL (S p) g) (fzW_L _ _ _) (fbehindV_L _ _) T ltac:(lia) _ l n r).
 unfold light in *. rewrite p4_eq in *.
 destruct Cases as [C0|C0];rewrite C0 in E,H |- *.
 - destruct (vword_t1_g1_law_hd (S p) Y ltac:(clear - P;lia) EY g 0 X ltac:(clear;lia) ltac:(clear - H J P Q;lia)
    ltac:(rewrite L;(clear - B H P Q;lia)) ltac:(rewrite L;(clear - V;lia)))
    as (Z & m & c & _ok & Id & Len & Eq & Cost & Run).
   rewrite ?L in Len,Cost,Eq.
   exists Z,m,c. split;[intro X0;rewrite X0 in Len;cbn in Len;lia|].
   split;[exact Len|]. split;[reflexivity|]. split;[lia|]. split;[exact Cost|].
   exact Run.
 - destruct (vword_t1_g3_law_hd (S p) Y ltac:(clear - P;lia) EY g 0 X ltac:(clear;lia) ltac:(clear - H J P Q;lia)
    ltac:(rewrite L;(clear - B H P Q;lia)) ltac:(rewrite L;(clear - V;lia)))
    as (Z & m & c & _ok & Id & Len & Eq & Cost & Run).
   rewrite ?L in Len,Cost,Eq.
   exists Z,m,c. split;[intro X0;rewrite X0 in Len;cbn in Len;lia|].
   split;[exact Len|]. split;[reflexivity|]. split;[(clear - E Eq P Q;lia)|]. split;[exact Cost|].
   exact Run.
Qed.
End lin3e624_odd.

Module lin3e624_run.
Import lin3r_rules lin3k_phi lin3d25_train lin3e107_cfold lin3e17_val lin3e51_wake lin3e233_word lin3e233_middle lin3e292_room lin3e292_odd
 lin3e292_even lin3e292_train lin3e136_fs lin3e292_choose lin3e402_finish lin3e126_dv lin3e133_foldv lin3e133_vlife lin3e52_even lin3e624_price
 lin3e624_gate lin3e624_even lin3e624_odd lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition vSize o p := 8*Lp (widthAt o p)+4*p+18.
Lemma v_wake q p I W G l n :
 let o:=parity I in let w:=widthAt o p in let s:=lane o (S q) (creditAt o q p I) in
 separation q p -> lin3e233_middle.middle q I -> Rep (firstOdd q I) W G ->
 exists X U m, Rep s X U /\
 cfgS (firstOdd q I) W l n ([S0]^^(N.to_nat G) *> lin3e52_even.fzV (S (S p)) 0inf) -[tm]->*
 cfgS s X l m ([S0]^^(N.to_nat U) *> trainR (dts w) (Dv *> 0inf)) /\
 m+clS s X+N.to_nat U+tlenN (dtsN w)+10=n+clS (firstOdd q I) W+N.to_nat G+vSize o p.
Proof.
 intros o w s A M R. unfold w,s,vSize,o,parity.
 destruct (Nat.even (bres I)) eqn:E.
 - destruct (even_contactV q p I 0 A M E W G R l n 0inf) as (X & U & m & P & Run & Eq).
   unfold fbehindV in Run. rewrite !zinf in Run. rewrite fbVL_len in Eq.
   exists X,U,m. split;[exact P|]. split;[exact Run|].
   change (m+clS (even_wake q p I) X+N.to_nat U+tlenN (dtsN p)+10=
     n+clS (firstOdd q I) W+N.to_nat G+(8*Lp p+4*p+18)). lia.
 - destruct (odd_contactV q p I 0 A M E W G R l n 0inf) as (X & U & m & P & Run & Eq).
   unfold fbehindV in Run. rewrite !zinf in Run. rewrite fbVL_len in Eq.
   exists X,U,m. split;[exact P|]. split;[exact Run|].
   change (m+clS (odd_wake q p I) X+N.to_nat U+tlenN (dtsN (S p))+10=
     n+clS (firstOdd q I) W+N.to_nat G+(8*Lp (S p)+4*p+18)). lia.
Qed.
Theorem v_sweep q p I W G l n :
 let o:=parity I in let s:=firstOdd q I in
 separation q p -> lin3e233_middle.middle q I -> Rep s W G ->
 exists dst,cfgS s W l n ([S0]^^(N.to_nat G) *> lin3e52_even.fzV (S (S p)) 0inf) -[tm]->+ dst /\
 outcome o (heightAt o q p) (vBill o q p I) l (n+clS s W+N.to_nat G+vSize o p-10) dst.
Proof.
 intros o s A M R.
 destruct (v_wake _ _ _ _ _ l n A M R) as (X & U & m & P & Run & Eq).
 destruct (train_ready o _ _ _ A M) as (H & L & B).
 pose proof (vtrainC_ok _ _ _ (train_after o _ _ _ H L B)) as T. rewrite dts_dtsN in T.
 destruct (T X U P l m (Dv *> 0inf)) as (Z & V & j & J & Move & Cost).
 destruct (v_finish o q p I Z V l j A M J) as (dst & Path & Out).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ (evstep_trans _ _ _ _ Run Move) Path)|].
 unfold vBill,heightAt in Out. rewrite Cost in Out. fold o s in Eq.
 replace (n+clS s W+N.to_nat G+vSize o p-10) with
   (m+clS (lane o (S q) (creditAt o q p I)) X+N.to_nat U+tlenN (dtsN (widthAt o p))) by lia.
 exact Out.
Qed.
End lin3e624_run.

Module lin3e624_vsend.
Import lin3e213_train lin3e233_middle lin3e246_phase lin3e292_room lin3e292_choose lin3r_rules lin3t_round lin3b1_jump lin3e190_merge lin3e194_cut
 lin3e292_account lin3e276_enter lin3e292_price lin3e20_zone lin3e624_price lin3e624_run lin3e624_vpaid lin3e621_exit lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition vReturn q p I B :=
 let o:=parity I in let y:=heightAt o q p in
 let t:=vBill o q p I in
 Z.to_nat (vAmount o y t (B+vSize o p-10)).
Theorem send_V P x g G s m p l c :
 let q:=S (Pnx P) in let I:=reading P x g G in let o:=parity I in
 let v:=vReturn q p I (weight P x g G) in let y:=heightAt o q p in
 separation q p -> measured_child P x g s m ->
 stoppedOdd q (lin3e52_even.fzV (S (S p)) 0inf) c l s m G ->
 (p4 y<=Z.of_nat v)%Z /\
 exists dst,c -[tm]->+ dst /\ exitForm l v (vTail o y) dst.
Proof.
 intros q I o v y A M (Hit & Band & ->).
 set (F:=FO q t1) in *. set (U:=offset F s (N.to_nat G)) in *.
 set (j:=stopAt F U) in *. set (h:=remGap F U) in *.
 set (B:=mass F s (N.to_nat m) (N.to_nat G)) in *.
 destruct (lin3e351_odd.odd_exact q j h s G ltac:(destruct A;lia) Hit Band) as (W & R & E & D).
 rewrite D. set (I0:=atOdd q s G) in *.
 destruct (v_sweep q p I0 W (N.of_nat h) l (B-(cellsFN F j+h)) A Band R)
    as (dst & Run & Out).
 rewrite Nat2N.id in Run,Out. fold F in E. rewrite E in Out.
 assert (C:cellsFN F j+h<=B) by exact (no_truncation q s G m (proj1 M)).
 replace (B-(cellsFN F j+h)+cellsFN F j+h) with B in Out by lia.
 destruct (read_child P x g G s m M) as (L & J). fold I q I0 F B in L,J.
 unfold y,v,o,vReturn. rewrite L,J.
 pose proof (v_large (parity I0) q p I0 (B+vSize (parity I0) p-10) A Band) as Low.
 pose proof (four_pos (heightAt (parity I0) q p)).
 split;[lia|]. exists dst. split;[exact Run|]. exact (v_form (parity I0) (heightAt (parity I0) q p) (vBill (parity I0) q p I0) (B+vSize (parity I0) p-10) l dst ltac:(lia) Out).
Qed.
End lin3e624_vsend.

Module lin3e625_walk.
Import lin3b2_rle lin3c3_marker lin3e20_asc lin3e9_inv lin3e9_ret lin3c9_glue lin3e25_body lin3e197_span lin3e624_vpaid lin3e621_exit lin3e101_root
 lin3r_round.
Lemma cancel6 (s t:side) : mk6 *> s=mk6 *> t -> s=t.
Proof. unfold mk6. cbn. intro H. now injection H. Qed.
Lemma V_walk o y l Bs v dst :
 exitForm (ls l (btoks Bs)) v (vTail o y) dst ->
 exists R R0 Us b, vTail o y=den R 0inf /\
 ge2 Us /\ (2<=b)%N /\ dst=Walk l (Us++Bs) b R0 /\
 gapsR Us ([S0]^^(N.to_nat (b-2)) *> den R0 0inf)=
   [S0]^^v *> den R 0inf.
Proof.
 intros [(tail & F & ->)| ->].
 - assert (D:Fin tail).
   { destruct o.
     - change (mk6 *> lin3e197_span.behind (S y) 0 0inf=mk6 *> tail) in F.
       apply cancel6 in F. rewrite <-F.
       unfold lin3e197_span.behind. apply Fin_pow. apply Fin_trainR.
       apply Fin_app. apply Fin_pow. apply Fin_app. apply Fin_pow. exists (@nil run);reflexivity.
     - change (mk6 *> ([S1] *> rs (T1 :: lin3e51_wakef.fzr (S y)) 0inf)=mk6 *> tail) in F.
       apply cancel6 in F. rewrite <-F.
       apply (Fin_fzrest (S y) 0inf). exists (@nil run);reflexivity. }
   destruct D as [R0 D]. destruct (v_finite o y) as [R E].
   exists R,R0,[N.of_nat (v+2)],2%N. split;[exact E|].
   split;[repeat constructor;lia|]. split;[lia|]. split.
   + unfold Walk,lin3w_wipe.CHr. rewrite <-D,btoks_app,ls_app. change (btoks [N.of_nat (v+2)]) with [2;N.to_nat (N.of_nat (v+2))].
     rewrite Nat2N.id. reflexivity.
   + rewrite <-D,<-E,F. cbn [gapsR].
     replace (N.to_nat (N.of_nat (v+2)-2)) with v by lia. reflexivity.
 - destruct (v_finite o y) as [R E].
   exists R,R,(@nil N), (N.of_nat (v+2)). split;[exact E|].
   split;[constructor|]. split;[lia|]. split.
   + unfold Walk,lin3w_wipe.CHr. rewrite E,Nat2N.id.
     pose proof (lin3r_round.rs_repP (S v) [] (den R 0inf)) as H. rewrite app_nil_r in H.
     rewrite H. replace (v+2) with (S (S v)) by lia. reflexivity.
   + replace (N.to_nat (N.of_nat (v+2)-2)) with v by lia. reflexivity.
Qed.
End lin3e625_walk.

Module lin3e625_rows.
Import lin3e277_rows lin3e258_forecast lin3e41_tow lin3e230_cost lin3r_rules lin3b2_rle lin3e257_gate lin3e257_budget lin3e20_asc lin3e9_inv
 lin3e279_rows lin3e20_zone lin3e34_tr lin3e9_ret lin3c9_glue lin3e223_place lin3e280_gap lin3e292_room lin3e292_choose lin3e292_send lin3e292_price
 lin3e624_vsend lin3e624_vpaid lin3r_round lin3e625_walk lin3e216_room lin3e93_sweep.
Fixpoint Vreceipt ds (ss:list lst) r p {struct ds} : bool*N :=
 match ds,ss with
 | d::tail,(rs,G,Some g,Some gf)::t=>
    let P:=dP d in let x:=outR d r (length rs) in
    let far:=Z.to_N (thirdGap P gf) in
    match tail with
    | []=>(choice P x g far,N.of_nat (vReturn (S (Pnx P)) p (reading P x g far) (weight P x g far)+2))
    | _::_=>Vreceipt tail t (forecast d r (length rs,G,Some g,Some gf)) p
    end
 | _,_=>(false,0%N)
 end.
Definition Vrebuilt ds p (answer:bool*N) R :=
 let o:=fst answer in
 vTail o (heightAt o (child_size ds) p)=den R 0inf /\
 (2<=snd answer)%N /\ (p4 (p+child_size ds)<=Z.of_N (snd answer-2))%Z.
Local Opaque choice amount thirdGap outR coin forecast restored bigToken lin3e276_trail.left_labels lin3e276_enter.measured_child.
Theorem V_unwind ds ss r s n l Rt p c :
 let answer:=Vreceipt ds ss r p in let a:=snd answer in
 separation (child_size ds) p -> lin3e52_even.fzV (S (S p)) 0inf=den Rt 0inf ->
 stopped_rows ds ss r s n l Rt c ->
 exists R R0 Bs b, Vrebuilt ds p answer R /\ ge2 Bs /\ (2<=b)%N /\
 c -[tm]->+ Walk l Bs b R0 /\
 gapsR Bs ([S0]^^(N.to_nat (b-2)) *> den R0 0inf)=
   [S0]^^(N.to_nat (bigToken s n-2)) *> den (rebuild ds ss r a R) 0inf.
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l answer a A E T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] z];try contradiction.
 destruct T as (Bs & u & m & X & Y & M & T).
 destruct t as [|e t].
 - destruct T as (-> & Stop). rewrite <-E in Stop.
   destruct (send_V _ _ _ _ _ _ p _ _ A M Stop) as (L0 & dst & Run & Exit).
   set (o:=fst answer). set (v:=vReturn (S (Pnx (dP d))) p
     (reading (dP d) (outR d r (length rs)) g (Z.to_N (thirdGap (dP d) gf)))
     (weight (dP d) (outR d r (length rs)) g (Z.to_N (thirdGap (dP d) gf)))).
   change (p4 (heightAt o (child_size [d]) p)<=Z.of_nat v)%Z in L0.
   assert (K:(2<=a)%N) by (change (2<=N.of_nat (v+2))%N;lia).
   assert (V:(p4 (p+child_size [d])<=Z.of_N (a-2))%Z).
   { pose proof (compare_p4 (p+child_size [d]) (heightAt o (child_size [d]) p)
       ltac:(unfold heightAt,widthAt;destruct o;lia)).
     change a with (N.of_nat (v+2)). lia. }
   destruct (V_walk o (heightAt o (child_size [d]) p) l Bs v dst Exit)
     as (R & R0 & Us & b & F & Ge & L & Eq & Gap).
   replace v with (N.to_nat (a-2)) in Gap by (change a with (N.of_nat (v+2));lia).
   rewrite Eq in Run.
   exists R,R0,(Us++Bs),b. split;[exact (conj F (conj K V))|].
   split;[apply Forall_app;exact (conj Ge Y)|]. split;[exact L|]. split;[exact Run|].
   rewrite lin3e9_ret.gapsR_app,Gap. exact (restore_row _ _ _ _ _ _ a R X).
 - destruct (IH z _ u m (ls l (btoks Bs)) A E T)
     as (R & R0 & Us & b & F & Ge & L & Run & Gap).
   exists R,R0,(Us++Bs),b. split;[exact F|].
   split;[apply Forall_app;exact (conj Ge Y)|]. split;[exact L|]. split.
   + unfold Walk in Run |- *. rewrite btoks_app,ls_app. exact Run.
   + rewrite lin3e9_ret.gapsR_app,Gap,(child_coin d r rs G g gf u m M).
     exact (restore_row _ _ _ _ _ _ (coin d r (rs,G,Some g,Some gf))
       (rebuild (e::t) z (forecast d r (brief (rs,G,Some g,Some gf))) a R) X).
Qed.
End lin3e625_rows.

Module lin3e626_limit.
Import lin3k_phi lin3e213_train lin3e214_end lin3e216_room lin3e233_middle lin3e292_room lin3e292_end lin3e292_choose lin3e402_gate lin3e292_sweep
 lin3e292_return lin3e624_price lin3e624_run lin3e624_vpaid lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma size_cost o q p I B :
 separation q p -> lin3e233_middle.middle q I -> Z.of_nat B<=8*p4 q ->
 let h:=p4 (heightAt o q p) in
 Z.of_nat (B+8*Lp (widthAt o p)+4*p+22)<=12*h /\
 p4 (p+q)<=h<=16*p4 (p+q).
Proof.
 intros A M L h. destruct (ranges _ _ _ A M) as (_ & T & W & X & Y & _).
 pose proof (scale_square p ltac:(destruct A;lia)) as Z0.
 pose proof (compare_p4 q (heightAt o q p) ltac:(unfold heightAt,widthAt;destruct o;lia)).
 pose proof (compare_p4 (p+q) (heightAt o q p) ltac:(unfold heightAt,widthAt;destruct o;lia)).
 pose proof (compare_p4 (heightAt o q p) (S (S (p+q))) ltac:(unfold heightAt,widthAt;destruct o;lia)) as E.
 rewrite !fourS in E. unfold h. destruct o;cbn [widthAt] in *;nia.
Qed.
Lemma B_cap o q p I B :
 separation q p -> lin3e233_middle.middle q I -> Z.of_nat B<=8*p4 q ->
 backValue o q p I B<=8192*p4 (p+q).
Proof.
 intros A M L. destruct (size_cost o q p I B A M L) as (H & _ & U).
 destruct (v_bill o q p I A M) as (_ & T).
 pose proof (four_pos (widthAt o p)).
 pose proof (four_pos (heightAt o q p)).
 unfold backValue,score,totalLen,exitValue,sizeAt. unfold vBill,vLimit in T.
 unfold extent. destruct o;cbv iota.
 - lia.
 - change (2+heightAt false q p)%nat with (S (S (heightAt false q p))). rewrite !fourS. lia.
Qed.
Lemma V_cap o q p I B :
 separation q p -> lin3e233_middle.middle q I -> Z.of_nat B<=8*p4 q ->
 vAmount o (heightAt o q p) (vBill o q p I) (B+vSize o p-10)<=8192*p4 (p+q).
Proof.
 intros A M L. destruct (size_cost o q p I B A M L) as (H & _ & U).
 destruct (v_bill o q p I A M) as (T & _).
 pose proof (four_pos (widthAt o p)).
 pose proof (four_pos (heightAt o q p)).
 unfold vAmount,vSize,oneEnd,evenEnd. rewrite !fourS. destruct o;lia.
Qed.
End lin3e626_limit.

Module lin3e626_leaf.
Import lin3e213_train lin3e277_rows lin3e258_forecast lin3e41_tow lin3e230_cost lin3e257_gate lin3e9_inv lin3e279_rows lin3e34_tr lin3e292_room
 lin3e292_return lin3e292_choose lin3e292_price lin3e293_unwind lin3e624_vsend lin3r_round lin3e625_rows lin3e422_light lin3e626_limit lin3e233_middle
 lin3e93_sweep.
Fixpoint leafReading ds (ss:list lst) r {struct ds} : Z :=
 match ds,ss with
 | d::tail,(rs,G,Some g,Some gf)::t=>
    match tail with
    | []=>reading (dP d) (outR d r (length rs)) g (Z.to_N (thirdGap (dP d) gf))
    | _::_=>leafReading tail t (forecast d r (length rs,G,Some g,Some gf))
    end
 | _,_=>0%Z
 end.
Local Opaque weight reading p4 parity backValue thirdGap outR forecast.
Lemma leaf_receipts ds ss r s n l R c p :
 let q:=child_size ds in let I:=leafReading ds ss r in let o:=parity I in
 light_rows ds ss r -> stopped_rows ds ss r s n l R c ->
 exists B,lin3e233_middle.middle q I /\ (Z.of_nat B<=8*p4 q)%Z /\
 receipt ds ss r p=(o,Z.to_N (backValue o q p I B)) /\
 Vreceipt ds ss r p=(o,N.of_nat (vReturn q p I B+2)).
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l q I o Light T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] z];try contradiction.
 destruct T as (Bs & u & m & X & Y & M & T).
 destruct t as [|f t].
 - destruct T as (_ & _ & Band & _).
   pose proof (proj1 (read_child _ _ _ (Z.to_N (thirdGap (dP d) gf)) _ _ M)) as E.
   exists (weight (dP d) (outR d r (length rs)) g (Z.to_N (thirdGap (dP d) gf))).
   split;[unfold I;cbn [leafReading];rewrite E;exact Band|].
   exact (conj Light (conj eq_refl eq_refl)).
 - exact (IH z _ u m (ls l (btoks Bs)) Light T).
Qed.
Lemma receipt_limits ds ss r s n l R c p :
 let q:=child_size ds in let I:=leafReading ds ss r in let o:=parity I in
 separation q p -> light_rows ds ss r -> stopped_rows ds ss r s n l R c ->
 fst (receipt ds ss r p)=o /\ fst (Vreceipt ds ss r p)=o /\
 (Z.of_N (snd (receipt ds ss r p)-2)<=8192*p4 (p+q))%Z /\
 (Z.of_N (snd (Vreceipt ds ss r p)-2)<=8192*p4 (p+q))%Z.
Proof.
 intros q I o A L T.
 destruct (leaf_receipts _ _ _ _ _ _ _ _ p L T) as (B & M & H & E & F).
 rewrite E,F. cbn [fst snd]. fold q I o.
 split;[reflexivity|]. split;[reflexivity|].
 pose proof (B_cap o q p I B A M H).
 pose proof (V_cap o q p I B A M H).
 pose proof (four_pos (p+q)). unfold vReturn. fold o. lia.
Qed.
End lin3e626_leaf.

Module lin3e626_close.
Import Individual62 lin3r_rules lin3e366_train lin3e91_chain lin3e525_bridge lin3b2_rle lin3e615_edit lin3e626_kind lin3e626_leaf lin3e93_sweep.
Local Opaque lin3e223_place.bigToken lin3e224_rear.carryData lin3e281_clear.cleared lin3e41_tow.zoneT freeAt lin3e612_all.exitRear
 lin3e540_touch.atDate lin3e221_loop.level lin3e584_plan.altitude lin3e597_height.contactHeight.
Section Far. Context {ic:lin3e476_step.Far}.
Definition contactScale s q e :=
 match s with Swept _ => sizeD q (e-2) | _ => q end.
Definition contactDigit s b ds ss r :=
 match s with Swept _ => b mod 4 | _ => bres (leafReading ds ss r) end.
Definition farReturn n Q s p q rho z c :=
 exists R v dst,suffix (nextKind s rho) (nextSize s p q rho)=den R 0inf /\
 payBand p q v /\ c -[tm]->+ dst /\ freeAt n (Fb1R (S n)) R (S Q) (paidRows v z) dst.
End Far.
End lin3e626_close.

Module lin3e626_direct.
Import lin3e213_train lin3e277_rows lin3r_rules lin3b2_rle lin3e20_asc lin3e279_rows lin3e9_ret lin3e223_place lin3e280_gap lin3m2_ahalf lin3e292_room
 lin3e293_unwind lin3e625_rows lin3e428_rows lin3e426_rows lin3e422_light lin3e233_mark lin3e233_train lin3e366_train lin3e626_kind lin3e626_leaf
 lin3e77_real lin3e93_sweep.
Definition directGuard s p q :=
 match s with
 | Swept _ => False
 | DeathTrain => scales3 q p
 | _ => separation q p
 end.
Lemma train_band q p v :
 (p4 (sizeD q p)<=4*Z.of_N (v-2))%Z -> (Z.of_N v<=4*p4 (sizeD q p))%Z ->
 payBand p q (N.to_nat (v-2)).
Proof.
 replace (sizeD q p) with (S (S (S (S (S (p+q)))))) by (unfold sizeD,z3;lia).
 rewrite !fourS. pose proof (four_pos (p+q)). unfold payBand. lia.
Qed.
Local Opaque child_size receipt Vreceipt stopped_rows p4 leafReading.
Section Far. Context {ic:lin3e476_step.Far}.
Theorem direct_closed s p ds ss r t n l Rt c :
 let q:=child_size ds in let rho:=bres (leafReading ds ss r) in
 directGuard s p q -> suffix s p=den Rt 0inf ->
 light_rows ds ss r -> stopped_rows ds ss r t n l Rt c ->
 exists R R0 Bs b a, suffix (nextKind s rho) (nextSize s p q rho)=den R 0inf /\
 payBand p q (N.to_nat (a-2)) /\ (2<=a)%N /\ ge2 Bs /\ (2<=b)%N /\
 c -[tm]->+ Walk l Bs b R0 /\
 gapsR Bs ([S0]^^(N.to_nat (b-2)) *> den R0 0inf)=
   [S0]^^(N.to_nat (bigToken t n-2)) *> den (rebuild ds ss r a R) 0inf.
Proof.
 intros q rho G E L T. destruct s;[contradiction| | |].
 - assert (A:scales3 q (S (S p)-2)) by (replace (S (S p)-2) with p by lia;exact G).
   destruct (bounded_rebuild ds ss r t n l Rt (S (S p)) c A E L T)
     as (R & Bs & v & ( (F & Low & H) & Cap) & Ge & Run & Gap).
   unfold bare_size in F,H,Cap. replace (S (S p)-2) with p in F,H,Cap by lia.
   exists R,R,Bs,v,v. rewrite <-train_transition.
   exact (conj F (conj (train_band _ _ _ H Cap) (conj Low (conj Ge (conj Low (conj Run Gap)))))).
 - destruct (receipt_limits _ _ _ _ _ _ _ _ p G L T) as (O & _ & Max & _).
   assert (Z:WOv (S (S p)) *> 0inf=den Rt 0inf) by (rewrite WOv_fzB by lia;exact E).
   destruct (direct_unwind ds ss r t n l Rt p c G Z T) as (R & R0 & Bs & b & (F & Low & Min) & Ge & U & Run & Gap).
   exists R,R0,Bs,b,(snd (receipt ds ss r p)). rewrite <-B_transition. rewrite O in F.
   split;[exact F|]. split;[unfold payBand,q;lia|].
   exact (conj Low (conj Ge (conj U (conj Run Gap)))).
 - destruct (receipt_limits _ _ _ _ _ _ _ _ p G L T) as (_ & O & _ & Max).
   destruct (V_unwind ds ss r t n l Rt p c G E T) as (R & R0 & Bs & b & (F & Low & Min) & Ge & U & Run & Gap).
   exists R,R0,Bs,b,(snd (Vreceipt ds ss r p)). rewrite <-V_transition. rewrite O in F.
   split;[exact F|]. split;[unfold payBand,q;lia|].
   exact (conj Low (conj Ge (conj U (conj Run Gap)))).
Qed.
End Far.
End lin3e626_direct.

Module lin3e631_death.
Import Individual62 lin3r_rules lin3d25_train lin3e213_train lin3e51_wake lin3r_round lin3w_wipe lin3e626_kind lin3e203_train lin3e201_wake lin3d28_dd
 lin3e107_cfold lin3e136_fs lin3e197_span lin3e13_turn lin3e52_even lin3e82_word lin3e292_return lin3e93_sweep.
Section Far. Context {ic:lin3e476_step.Far}.
Lemma death_markers p :
 suffix DeathTrain p=trainR (dts (S (S p))) (Dd *> 0inf).
Proof.
 unfold suffix,lin3e197_span.behind.
 replace (S (S p)-1) with (S p) by lia.
 fold (back1 (S p) 0 0inf). rewrite train_id by lia. rewrite dts_dtsN. reflexivity.
Qed.
Definition deathPay q m D B :=
 (1+Z.of_nat (B+trainMass m+15)+64*trainOut q m D+80-4*Z.of_nat (3+(m+q)))%Z.
Lemma death_finish q m D B l c :
 10<=m -> tailState q m D B l (Dd *> 0inf) c ->
 exists a,2<=a /\ Z.of_nat a=deathPay q m D B /\
 c -[tm]->+ backState true (3+(m+q)) l a.
Proof.
 intros A (R & U & X & n & L & E & M & ->).
 set (z:=m+q) in *. set (T:=trainOut q m D) in *.
 assert (RX:Rep (KE,[],z,T) X 2).
 { split;[intro F;rewrite F in L;cbn in L;unfold z in *;lia|]. split;[exact L|].
   split;[reflexivity|]. unfold Eh. change (hv []) with 0%Z. lia. }
 pose proof (four_pos 0).
 assert (F:vend (KE,[],z,T) true 0=Some (KV,[],3+z,(64*T+80)%Z)).
 { unfold vend,lval. rewrite R. change (hv []) with 0%Z. rewrite Z.mul_0_l,Z.add_0_r.
   rewrite (proj2 (Z.leb_le 0 (T+Z.of_nat 2)) ltac:(lia)). change (Z.of_N 0) with 0%Z. rewrite Z.sub_0_r. reflexivity. }
 destruct (freeze_V_blank _ _ _ (3+z) _ ltac:(lia) (vendC_ok _ _ _ _ F) ltac:(lia)
    X 2%N RX l [] n) as (a & Run & Eq).
 change (Z.of_nat a=(Z.of_nat (n+cl KE [] X+2+(15+0))+ (64*T+80)-4*Z.of_nat (3+z))%Z) in Eq.
 exists (S a). split;[lia|]. split;[unfold deathPay;fold T z;lia|].
 unfold lin3w_wipe.CHr in Run. change (rs (repeat Tp a) _) with
   (rs (tl0 (repeat Tp (S a))) (lin3e52_even.fzV (3+z) 0inf)) in Run.
 rewrite rs_tl0_rep in Run. exact Run.
Qed.
End Far.
End lin3e631_death.

Module lin3e631_frozen.
Import Individual62 lin3r_rules lin3e213_contact lin3e214_end lin3e240_guard lin3e626_kind lin3e242_exit lin3e242_limit lin3e242_fall lin3e249_fall
 lin3e249_guard lin3e249_room lin3e136_fs lin3e77_real lin3e197_span lin3e93_sweep.
Section Far. Context {ic:lin3e476_step.Far}.
Lemma occupied_B q p D B l :
 scales4 q (S p) -> (p4 q<=2*D /\ 2*D<3*p4 q)%Z -> ready q D B ->
 exists a,(Z.of_nat a=credit4 q (S p) D B /\ p4 (finalSize q (S p))<=Z.of_nat a)%Z /\
 point q D B l (suffix PlainB p) -[tm]->+ exit4 (finalSize q (S p)) l a 0 0inf.
Proof.
 intros A G H. set (e:=finalSize q (S p)).
 set (g:=Z.to_nat (32*p4 e)).
 destruct (through4 q (S p) D B g l 0inf A ltac:(unfold g,e;lia) G H)
   as (dst & Run & a & b & Y & _ & ->).
 rewrite zinf,WOv_fzB in Run by lia.
 unfold exit4,lin3e197_span.behind in Run. rewrite zinf in Run.
 exists a. exact (conj Y Run).
Qed.
Lemma occupied_V q p D B l :
 scales5 q (S p) -> (p4 q<=2*D /\ 2*D<3*p4 q)%Z -> ready q D B ->
 exists a,(2<=a)%N /\ Z.of_N a=token5 q (S p) D B /\
 point q D B l (suffix FrozenV p) -[tm]->+ overflow5 l (final5 (S p+q)) a.
Proof.
 intros A G H. apply overflowV;[exact A| |exact H].
 destruct A as [[U V] _]. pose proof (scale_square q ltac:(lia)).
 pose proof (base_range q). unfold within5,value. nia.
Qed.
End Far.
End lin3e631_frozen.

Module lin3f44_endv.
Import lin3r_rules lin3e17_val lin3e107_cfold lin3e626_kind lin3e126_foldz lin3e133_vlife lin3e133_foldv lin3e93_sweep.
Local Opaque lin3e27_geo.lam2 lin3e573_order.valueAt lin3e554_source.initialUpper lin3e137_cnt.cntA lin3e107_sweep.vfrzX vmk vend p4 lin3e111_marg.BQ.
Definition wakesV s p Y g a :=
 forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep a W' G' /\
 cfgS s W l n ([S0]^^(N.to_nat G) *> fzW p Y ([S0]^^(NV p+g) *> r)) -[tm]->*
 cfgS a W' l n' ([S0]^^(N.to_nat G') *> fbehindV p g r) /\
 n'+clS a W'+N.to_nat G'+length (fbVL p g)=n+clS s W+N.to_nat G+length (fzWL p Y (NV p+g)).
Lemma wakeV_join s p Y g a st :
 wakesV s p Y g a -> vobjZ a (ZV (dtsN p) (N.of_nat g))=Some st ->
 StepOKC s (fun r => fzW p Y ([S0]^^(NV p+g) *> r)) (length (fzWL p Y (NV p+g))) st.
Proof.
 intros Wk E W G Rp l n r.
 destruct (Wk W G Rp l n r) as (W1 & G1 & n1 & Rep1 & Run1 & Len1).
 destruct (vobjZC_ok _ _ _ E W1 G1 Rep1 l n1 r) as (W2 & G2 & n2 & Rep2 & Run2 & Len2).
 exists W2,G2,n2. split;[exact Rep2|]. split.
 - eapply evstep_trans;[exact Run1|].
   cbn [objZ] in Run2. rewrite Nat2N.id,dts_dtsN in Run2. exact Run2.
 - rewrite fbVL_len in Len1. cbn [olenZ1] in Len2. rewrite Nat2N.id in Len2. lia.
Qed.
Definition farOKd (kind:suffixKind) (kk:kd) :=
 match kind with
 | DeathTrain => kk<>KV
 | PlainB => kk=KE
 | FrozenV => kk=KE
 | _ => False
 end.
End lin3f44_endv.
