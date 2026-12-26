(* lin3xs6_z_w12_guards: lin3w12_guards WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3w12_guards. *)
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e257_measured lin3e259_index lin3e41_tow lin3e504_hist lin3e565_seed lin3e565_tail lin3e570_row lin3e584_plan lin3e584_row lin3e653_find lin3e659_bound lin3e671_law lin3e695_law lin3e699_guard lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e720_land lin3e729_caller lin3e765_back lin3f10_guard lin3xs6_z_f10_guard lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3f59_rows lin3i08_join lin3i12_fee lin3i12_rows lin3i17_zone lin3i41_prices lin3i42_link lin3xs6_z_i42_link lin3i43_slots lin3i48_level lin3i48_shape lin3i49_form lin3xs6_z_i49_form lin3i49_rows lin3v11_tie lin3xs6_z_v11_tie lin3v11_tierows lin3xs6_z_v11_tierows lin3v14_face lin3xs6_z_v14_face lin3v15_last lin3xs6_z_v15_last lin3w01_ties lin3w01_tiesb lin3w03_size lin3xs6_z_w03_size lin3w12_rowg lin3xs6_z_w12_rowg.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e223_place lin3e227_upper lin3e257_measured lin3e504_hist lin3e659_bound lin3e671_law lin3e714_train lin3xs6_z_e714_train.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e259_index lin3e695_law.
From L3 Require Import lin3e653_find lin3e695_law lin3e671_law.
From L3 Require Import lin3e720_land lin3f10_guard lin3xs6_z_f10_guard.
From L3 Require Import lin3e565_tail lin3e565_seed lin3e570_row lin3e714_train lin3xs6_z_e714_train.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e671_law lin3e223_place lin3e699_guard.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard lin3e659_bound lin3e716_iter lin3e504_hist lin3e714_train lin3xs6_z_e714_train lin3e695_law lin3e653_find.
From L3 Require Import lin3e729_caller lin3f27_link lin3xs6_z_f27_link lin3f27_fold.
From L3 Require Import lin3e20_zone lin3f27_link lin3xs6_z_f27_link lin3f27_fold.
Import ListNotations.
From L3 Require Import lin3e584_row lin3e695_law.
From L3 Require Import lin3e570_row lin3f27_link lin3xs6_z_f27_link lin3e659_bound lin3e729_caller lin3e716_iter lin3f59_rows lin3e765_back lin3f27_fold lin3e653_find lin3e565_tail.
From L3 Require Import lin3w12_guards.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom rearAfter lin3e653_start.horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e653_start.horizonY lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt rowPrice tollL rowFund returnFields rowGrow midLow rowFront botMg limitAt lin3e653_site.fourthAge.
Local Open Scope nat_scope.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation profile := lin3e584_row.profile.
Local Notation amount := lin3e584_plan.amount.
Local Notation gfront := lin3i42_link.gfront.
Local Notation rowD := lin3f27_fold.rowD.
Local Notation rOK := lin3xs6_z_f10_guard.rOK.
Local Notation rowsAll2 := lin3xs6_z_w03_size.rowsAll2.
Local Notation frontOf := lin3w12_rowg.frontOf.
Definition freeAt (mg:Z) (w:rowD) (f f':gfront) : Prop := let '(d,r,u,m,v):=w in
 (forall lo hi,Z.to_nat (mg-536870912)+(Pnx (dP d)+39)<=lo -> hi+lin3f27_link.rowGrow d r u m+4<=lin3e714_train.limit (dP d) ->
   lin3xs6_z_v11_tierows.rowGuardG2 mg d r u m v f lo hi) /\
 lin3v11_tierows.rowFrontG2 d r u m v f=f'.
Lemma tie_free k i u mg fr j s :
 S i+6<=k -> lin3e765_back.indexAge k i=u -> limitAt (profile k (S i)) (amount k (S i)) u=u ->
 rOK mg -> rOK (mg+1) -> s<=3 -> u=thirdDate j+s -> fr<>F1 ->
 freeAt mg (lin3i48_shape.aboveRow k i) (fr,3) (frontOf s,3).
Proof.
 intros K I L R0 R1 S U Nf. unfold lin3i48_shape.aboveRow. cbv zeta. rewrite I,L. unfold freeAt.
 set (d:=profile k (Datatypes.S i)). set (r:=amount k (Datatypes.S i)).
 assert (B:lin3f59_rows.basicRow (d,r,u,u,returnFields d r u)) by (apply lin3i17_zone.basic_cut;[lia|lia|exact L]).
 pose proof B as (_ & R & Pl & _).
 assert (U0:2<=u) by (rewrite U;unfold thirdDate;lia).
 pose proof (lin3i17_zone.lam_profile k (Datatypes.S i) (k-(Datatypes.S i+6)) ltac:(lia) ltac:(lia)) as Lm. fold d in Lm.
 destruct (lin3w12_rowg.slot_any d r j s u R (proj1 (proj2 Pl)) Lm S U
   (fun a A=>lin3i12_fee.basic_early _ _ _ _ _ a B A)) as (Bg & Fb).
 assert (Eg:lin3i42_link.gapsG (fr,3) (u/2)=(FE,3)).
 { pose proof (lin3w01_ties.half_pos u U0) as H. destruct fr;
   first [exfalso;exact (Nf eq_refl)|exact (lin3w01_ties.gaps_fv (u/2) H)|exact (lin3w01_tiesb.gaps_other FE (u/2) ltac:(discriminate))]. }
 assert (Gk:lin3i42_link.gapsOKG (fr,3) (u/2)).
 { destruct fr;
   first [exfalso;exact (Nf eq_refl)|exact (lin3w01_ties.gok_fv (u/2))|exact (lin3w01_tiesb.gok_other FE (u/2) ltac:(discriminate))]. }
 refine (lin3xs6_z_w03_size.tie_gen mg d r u u _ (fr,3) (FE,3) (frontOf s,3) R0 R1 _ B ltac:(lia) Gk Eg _ Bg Fb).
 pose proof (proj1 (proj1 R)). lia.
Qed.
Lemma tie_gen2 mg d r u m v0 (f g f':gfront) v :
 rOK mg -> rOK (mg+1) -> 128<=dP d -> lin3f59_rows.basicRow (d,r,u,m,v0) -> 0<u ->
 lin3i42_link.gapsOKG f (u/2) -> lin3i42_link.gapsG f (u/2)=g ->
 lin3v11_tie.botOKG2 (dP d) g v -> lin3v11_tie.botG2 g v=f' ->
 (forall lo hi,Z.to_nat (mg-536870912)+(Pnx (dP d)+39)<=lo -> hi+lin3f27_link.rowGrow d r u u+4<=lin3e714_train.limit (dP d) ->
   lin3xs6_z_v11_tierows.rowGuardG2 mg d r u u v f lo hi) /\
 lin3v11_tierows.rowFrontG2 d r u u v f=f'.
Proof.
 intros R0 R1 L B U Gk Eg Bg Fb. split.
 - intros lo hi Lo Hi. apply lin3xs6_z_v11_tierows.guard_tie2;try assumption.
   + exact (lin3i17_zone.cut_gaps d r u m v0 B U).
   + rewrite Eg. exact Bg.
   + pose proof (lin3w03_size.tie_grow d r u). lia.
 - unfold lin3v11_tierows.rowFrontG2. rewrite Nat.sub_diag.
   change (lin3e716_iter.savedCount d r u (u/2) 0) with (u/2). cbn [lin3i42_link.midG]. rewrite Eg. exact Fb.
Qed.
Lemma tie_free_F1 k i u mg j s :
 S i+6<=k -> lin3e765_back.indexAge k i=u -> limitAt (profile k (S i)) (amount k (S i)) u=u ->
 rOK mg -> rOK (mg+1) -> s<=3 -> u=thirdDate j+s ->
 freeAt mg (lin3i48_shape.aboveRow k i) (F1,3) (backF1 s,3).
Proof.
 intros K I L R0 R1 S U. unfold lin3i48_shape.aboveRow. cbv zeta. rewrite I,L. unfold freeAt.
 set (d:=profile k (Datatypes.S i)). set (r:=amount k (Datatypes.S i)).
 assert (B:lin3f59_rows.basicRow (d,r,u,u,returnFields d r u)) by (apply lin3i17_zone.basic_cut;[lia|lia|exact L]).
 pose proof B as (_ & R & Pl & _).
 assert (U0:2<=u) by (rewrite U;unfold thirdDate;lia).
 pose proof (lin3i17_zone.lam_profile k (Datatypes.S i) (k-(Datatypes.S i+6)) ltac:(lia) ltac:(lia)) as Lm. fold d in Lm.
 pose proof (proj1 (lin3w12_rowg.slot_any d r j s u R (proj1 (proj2 Pl)) Lm S U
   (fun a A=>lin3i12_fee.basic_early _ _ _ _ _ a B A))) as Bw.
 assert (Sl:lin3v11_tie.botOKG2 (dP d) (F1,3) (returnFields d r u) /\
   lin3v11_tie.botG2 (F1,3) (returnFields d r u)=(backF1 s,3)).
 { destruct s as [|[|[|[|s]]]].
   - rewrite Nat.add_0_r in U.
     destruct (lin3i12_rows.none_bottom d r j R (proj1 (proj2 Pl)) Lm) as [F T].
     { intros a A. rewrite <-U in A. exact (lin3i12_fee.basic_early _ _ _ _ _ a B A). }
     rewrite <-U in F. rewrite F. split;[exact (conj T Logic.I)|reflexivity].
   - assert (Y:u=Datatypes.S (thirdDate (thirdLength u))).
     { rewrite (lin3w01_ties.len_of u j 1) by (clear - U;unfold thirdDate in U;lia). clear - U. lia. }
     destruct (lin3i12_fee.basic_fee _ _ _ _ _ B Lm Y) as (n & y & F & By & Rn & _). rewrite F. split.
     + split;[reflexivity|]. split;[discriminate|]. split;[reflexivity|exact By].
     + cbn [lin3v11_tie.botG2 lin3i42_link.botG fst snd]. rewrite Rn. reflexivity.
   - rewrite U in Bw |- *. rewrite (lin3i49_form.ret_cut d r j 2 ltac:(clear;lia)),(lin3i41_prices.fields_word d r j Lm) in Bw |- *.
     exact (lin3v11_tierows.slot_F1 _ _ _ None _ Bw (proj1 (proj2 Pl))).
   - rewrite U in Bw |- *. rewrite (lin3i49_form.ret_cut d r j 3 ltac:(clear;lia)),(lin3i43_slots.fields_pair d r j Lm) in Bw |- *.
     exact (lin3v11_tierows.slot_F1 _ _ _ (Some _) _ Bw (proj1 (proj2 Pl))).
   - exfalso. clear - S. lia. }
 destruct Sl as (Bg & Fb).
 refine (tie_gen2 mg d r u u _ (F1,3) (F1,3) _ _ R0 R1 _ B ltac:(lia) (lin3w01_ties.gok_f1 _) (lin3w01_ties.gaps_f1 _) Bg Fb).
 pose proof (proj1 (proj1 R)). lia.
Qed.
Lemma cut_free k i u m mg fr j s :
 S i+6<=k -> lin3e765_back.indexAge k i=m -> limitAt (profile k (S i)) (amount k (S i)) m=u ->
 rOK mg -> rOK (mg+1) -> s<=3 -> u=thirdDate j+s -> u<m -> 2*(8*k+64+8*(4+i))<=u ->
 (tollL (dP (profile k (S i)))<=rowPrice (profile k (S i)) (amount k (S i)) u)%Z ->
 wideMarker (profile k (S i)) (amount k (S i)) u+2<=u/2 -> 0<wideMarker (profile k (S i)) (amount k (S i)) (m-1) ->
 freeAt mg (lin3i48_shape.aboveRow k i) (fr,3) (frontOf s,3).
Proof.
 intros K I L R0 R1 S U J Big Toll A Last. unfold lin3i48_shape.aboveRow. cbv zeta. rewrite I. unfold freeAt.
 pose proof (lin3xs6_z_w12_rowg.cut_prof k (Datatypes.S i) (k-(Datatypes.S i+6)) m mg fr j s) as G. cbv zeta in G. rewrite L in G |- *.
 exact (G ltac:(clear;lia) ltac:(clear - K;lia) R0 R1 S U J ltac:(clear - Big;lia) Toll A Last).
Qed.
Lemma rowsAll2_app wa : forall fa wb fb mg P f,
 rowsAll2 mg P f wa fa -> rowsAll2 (mg+Z.of_nat (length wa))%Z (lin3f27_fold.liftP (length wa) P) (List.last fa f) wb fb ->
 rowsAll2 mg P f (List.app wa wb) (List.app fa fb).
Proof.
 induction wa as [|[[[[d r] u] m] v] wa IH];intros fa wb fb mg P f A B.
 - destruct fa;[|destruct A]. cbn [length lin3f27_fold.liftP List.last List.app] in *.
   replace (mg+Z.of_nat 0)%Z with mg in B by lia. exact B.
 - destruct fa as [|f' fa];[destruct A|]. cbn [lin3xs6_z_w03_size.rowsAll2] in A. destruct A as (EP & G & EF & Rest).
   cbn [List.app lin3xs6_z_w03_size.rowsAll2]. split;[exact EP|]. split;[exact G|]. split;[exact EF|].
   apply IH;[exact Rest|]. rewrite lin3i48_level.last_cons in B. cbn [length lin3f27_fold.liftP] in B.
   replace (mg+1+Z.of_nat (length wa))%Z with (mg+Z.of_nat (S (length wa)))%Z by lia. exact B.
Qed.
Lemma all_one mg P w f f' : (let '(d,_,_,_,_):=w in dP d=P) -> freeAt mg w f f' -> rowsAll2 mg P f [w] [f'].
Proof.
 destruct w as [[[[d r] u] m] v]. intros <- (A & B). cbn [lin3xs6_z_w03_size.rowsAll2]. split;[reflexivity|]. split;[exact A|]. split;[exact B|exact Logic.I].
Qed.
Theorem above_all k f z mg :
 (forall i,i<z -> freeAt (mg+Z.of_nat i)%Z (lin3i48_shape.aboveRow k i) (f i) (f (S i))) ->
 rowsAll2 mg (dP (profile k 1)) (f 0) (lin3i48_shape.aboveRows k z) (aboveF f z).
Proof.
 induction z as [|z IH];intro H;[exact Logic.I|].
 cbn [lin3i48_shape.aboveRows aboveF]. apply rowsAll2_app;[apply IH;intros i Hi;apply H;lia|].
 rewrite lin3i48_shape.above_len,aboveF_last. apply all_one;[|exact (H z ltac:(lia))].
 unfold lin3i48_shape.aboveRow. cbv zeta.
 clear IH H. induction z as [|z IH];[reflexivity|]. rewrite lin3w01_ties.scale_next,IH.
 clear IH. generalize (dP (profile k 1)). induction z as [|z IH];intro P;[reflexivity|].
 cbn [lin3f27_fold.liftP] in IH |- *. exact (IH (Pnx P)).
Qed.
Theorem rows_all2 k z f2 f3 f fr :
 7<=k ->
 freeAt 10 (lin3i48_shape.secondRow k) fr f2 -> freeAt 11 (lin3i48_shape.thirdRow k) f2 f3 ->
 freeAt 12 (lin3i48_shape.fourthRow k) f3 (f 0) ->
 (forall i,i<z -> freeAt (13+Z.of_nat i)%Z (lin3i48_shape.aboveRow k i) (f i) (f (S i))) ->
 rowsAll2 10 (Pnx (upperP k)) fr (lin3i48_shape.rowsOf k z) (f2::f3::f 0::aboveF f z).
Proof.
 intros K A B C D. pose proof (above_all k f z 13 D) as T.
 pose proof (lin3i48_shape.scale_top k 0) as S0. cbn [Nat.add lin3f27_fold.liftP] in S0. rewrite <-S0 in T.
 pose proof (lin3i49_rows.dp4 k (k-7) ltac:(clear - K;lia)) as E4.
 unfold lin3i48_shape.rowsOf,lin3i48_shape.secondRow,lin3i48_shape.thirdRow,lin3i48_shape.fourthRow,freeAt in *. cbv zeta in *.
 destruct A as (A1 & A2). destruct B as (B1 & B2). destruct C as (C1 & C2).
 cbn [lin3xs6_z_w03_size.rowsAll2].
 split;[reflexivity|]. split;[exact A1|]. split;[exact A2|].
 split;[reflexivity|]. split;[exact B1|]. split;[exact B2|].
 split;[exact E4|]. split;[rewrite <-E4;exact C1|]. split;[exact C2|exact T].
Qed.
Theorem guards_free n z (fr:lin3f27_link.front) qe fs :
 let k:=level n in let C:=lin3e671_law.rootDate k in let q:=lastTurn k in let T:=dP (profile k (S z)) in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 let gr:=lin3f27_link.rowGrow d r C (S q) in let gs:=lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf k z) in
 let f1:=lin3i42_link.botG (FE,3) (lin3e720_land.slots k C) in
 k=z+7 -> lin3e695_law.rootFirst k C -> 2*(8*k+64)<=C -> 0<wideMarker d r q -> fr<>FV ->
 Z.to_nat (13+Z.of_nat z-536870912)+(T+39+(2*(3+z)+1))<=qe /\ qe+gr+gs+gs+16<=48*T /\ qe+gr+gs<=16*T ->
 rowsAll2 10 (Pnx (upperP k)) f1 (lin3i48_shape.rowsOf k z) fs -> fst (List.last fs f1)=F1 ->
 lin3xs6_z_v14_face.guardsF n z fr qe (S q) (lin3e259_index.markerAt 2 C) (qe-(2*(3+z)+1)) qe (qe+gr+gs) fs.
Proof.
 intros k C q T d r gr gs f1 K First Big Lq Nf (S1 & S2 & _) Rows Fl.
 pose proof (lin3w03_size.limit_up k z K) as Lu. fold T in Lu.
 pose proof (lin3w03_size.root_floor k z) as Rf. fold T in Rf.
 assert (Ed:dP d=upperP k) by exact (lin3i08_join.root_scale k).
 apply (lin3xs6_z_v15_last.guards_first n z fr qe);fold k C q d r.
 - clear - K. lia.
 - exact First.
 - exact Big.
 - exact Lq.
 - exact Nf.
 - rewrite Ed. clear - S1 Rf. lia.
 - rewrite Ed. fold gr. clear - S2 Lu. lia.
 - fold gr f1. unfold lin3xs6_z_v15_last.rowsG. cbv zeta. fold k gs. split;[|split;[|split]].
   + apply (lin3xs6_z_w03_size.all_okL2 _ _ _ _ _ _ _ Rows).
     * rewrite lin3i48_shape.rows_len,(lin3i48_shape.scale_top k z). fold T. clear - S1. lia.
     * fold gs. pose proof (lin3i49_form.limit_mono (upperP k) (Pnx (upperP k)) ltac:(unfold Pnx;clear;lia)) as LM. clear - S2 Lu LM. lia.
   + apply le_n.
   + clear - S1. lia.
   + exact Fl.
Qed.
