From BusyCoq Require BB62 Helper TM.
From L3 Require Import lin3e107_cfold lin3e194_cut lin3e190_merge lin3e246_phase lin3e82_tok lin3m2_ahalf.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e257_gate.
From Coq Require Import Bool.
From L3 Require Import lin3b1_jump lin3s3_ret lin3e9_inv lin3e34_tr lin3e257_budget lin3e258_forecast lin3e276_trail lin3e276_enter lin3e277_rows lin3e280_gap lin3e20_asc lin3e230_cost.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e223_place lin3e41_tow lin3e582_path lin3e227_relay lin3e529_install lin3e281_clear lin3e20_zone lin3e279_rows lin3e9_ret lin3e197_span lin3b2_rle lin3c3_marker lin3r_round lin3t_round lin3e13_turn lin3e25_body lin3h05_origin lin3h07_young lin3h07_all lin3h08_back lin3h08_path lin3e235_price lin3e351_odd lin3e351_mass lin3e529_amount lin3e233_pass lin3e233_end lin3e233_train lin3e233_mark lin3e233_middle lin3e234_fall lin3h09_down lin3h09_side lin3h10_exit lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque mass stopMass stopValue thirdGap.
Definition exitToken q p I B :=
 (Z.of_nat (B+olen1 (lastObj p (paidG p)))-p4 p-43-32*train3 p I+128*p4 (z3 q p)
  +lin3e190_merge.bias [] (3+z3 q p) tE)%Z.
Definition leafT q p b v dst l Bs I B :=
 lin3e233_middle.middle q I /\ (2<=exitToken q p I B)%Z /\
 (8*p4 (3+z3 q p)<=Z.of_nat (evenRemainG q p I b))%Z /\
 dst=overflow3 l Bs (3+z3 q p) (Z.to_N (exitToken q p I B)) (evenRemainG q p I b) v.
Lemma leaf_exact P x g gf p b v Rt c l Bs s m :
 let q:=S (Pnx P) in let G:=Z.to_N (thirdGap P gf) in
 scales3 q p -> paidG p<=b -> (16*p4 (3+z3 q p)<=Z.of_nat b)%Z ->
 mk6 *> lin3e197_span.behind (S (S p)) b v=den Rt 0inf ->
 measured_child P x g s m ->
 stoppedOdd q (den Rt 0inf) c (ls l (btoks Bs)) s m G ->
 exists dst, c -[tm]->+ dst /\ leafT q p b v dst l Bs (stopValue P x g gf) (stopMass P x g gf).
Proof.
 intros q G A Paid High E Meas (H & M & ->).
 set (F:=FO q t1) in *. set (U:=offset F s (N.to_nat G)) in *.
 set (j:=stopAt F U) in *. set (h:=remGap F U) in *.
 set (B:=mass F s (N.to_nat m) (N.to_nat G)) in *.
 set (I:=atOdd q s G) in *.
 destruct (odd_exact q j h s G ltac:(destruct A;lia) H M) as (X & RX & Cells & Eq).
 fold I in RX,Cells,Eq.
 pose proof (paidG_eq p) as PU.
 assert (E':mk6 *> lin3e197_span.behind (S (S p)) (paidG p) ([S0]^^(b-paidG p) *> v)=den Rt 0inf).
 { rewrite <-E. unfold lin3e197_span.behind. rewrite <-zsplit.
   replace (paidG p+(b-paidG p)) with b by lia. reflexivity. }
 rewrite <-E',Eq,tail_any.
 destruct (vobjXC_ok _ _ _ (end3 q p I (paidG p) A M (Z.eq_le_incl _ _ (eq_sym PU))) X _ RX
   (ls l (btoks Bs)) (B-(cellsFN F j+h)) ([S0]^^(b-paidG p) *> v)) as (W & Z & u & Y & Run & T).
 rewrite Nat2N.id in Run,T.
 destruct (down_any q p I b W Z u A M High Y l Bs v) as (a & Ge & Tail & Price & End).
 pose proof (fits_stop F s (N.to_nat m) (N.to_nat G) (or_intror eq_refl) (proj1 Meas)) as Fit.
 change (cellsFN F j+h<=B) in Fit.
 fold F in Cells. rewrite Cells in T. fold F in T.
 assert (Full:full KE [] W u (N.to_nat Z+(b-paidG p))=B+olen1 (lastObj p (paidG p))+(b-paidG p)).
 { pose proof (f_equal (fun x=>x+(b-paidG p)) T) as T1. cbv beta in T1.
   unfold full. rewrite Nat.add_assoc. etransitivity;[exact T1|]. unfold lastObj. lia. }
 rewrite Full in Price.
 assert (Tok:Z.of_N a=exitToken q p I B).
 { unfold exitToken. unfold evenValueG in Price. lia. }
 destruct (stop_numbers _ _ _ gf _ _ Meas) as [I0 E0]. fold q G in I0,E0. fold F B in E0. fold I in I0.
 rewrite <-I0,<-E0.
 eexists. split;[exact (evstep_progress_trans _ _ _ _ Run End)|].
 split;[exact M|]. split;[lia|]. split;[exact Tail|].
 rewrite <-Tok,N2Z.id. reflexivity.
Qed.
Fixpoint valT (ds:list ldat) (ss:list lst) r {struct ds} : Z :=
 match ds,ss with
 | d::t,(rs,G,Some g,Some gf)::z =>
    match t with
    | [] => stopValue (dP d) (outR d r (length rs)) g gf
    | _::_ => valT t z (forecast d r (length rs,G,Some g,Some gf))
    end
 | _,_ => 0%Z
 end.
Fixpoint massT (ds:list ldat) (ss:list lst) r {struct ds} : nat :=
 match ds,ss with
 | d::t,(rs,G,Some g,Some gf)::z =>
    match t with
    | [] => stopMass (dP d) (outR d r (length rs)) g gf
    | _::_ => massT t z (forecast d r (length rs,G,Some g,Some gf))
    end
 | _,_ => 0
 end.
Definition tokT ds ss r p := exitToken (lin3e279_rows.child_size ds) p (valT ds ss r) (massT ds ss r).
Definition gapT ds ss r p b := evenRemainG (lin3e279_rows.child_size ds) p (valT ds ss r) b.
Fixpoint fallenT ds ss r s n l p b v0 dst {struct ds} : Prop :=
 match ds,ss with
 | d::tail,(rs,G,Some g,Some gf)::t=>
    let P:=dP d in let x:=outR d r (length rs) in
    let v:fields:=(length rs,G,Some g,Some gf) in
    exists Bs u m,
    left_labels P rs r s n Bs /\ ge2 Bs /\ measured_child P x g u m /\
    match tail with
    | []=>t=[] /\ leafT (S (Pnx P)) p b v0 dst l Bs (stopValue P x g gf) (stopMass P x g gf)
    | _::_=>fallenT tail t (forecast d r v) u m (ls l (btoks Bs)) p b v0 dst
    end
 | _,_=>False
 end.
Local Opaque leafT stoppedOdd left_labels measured_child.
Theorem rows_overT ds ss r s n l Rt p b v c :
 scales3 (child_size ds) p -> paidG p<=b -> (16*p4 (3+z3 (child_size ds) p)<=Z.of_nat b)%Z ->
 mk6 *> lin3e197_span.behind (S (S p)) b v=den Rt 0inf ->
 stopped_rows ds ss r s n l Rt c ->
 exists dst, c -[tm]->+ dst /\ fallenT ds ss r s n l p b v dst.
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l H Paid B E T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] u];try contradiction.
 destruct T as (Bs & a & m & X & Y & Z0 & T).
 destruct t as [|e t].
 - destruct T as (-> & T).
   destruct (leaf_exact (dP d) _ g gf p b v Rt c l Bs a m H Paid B E Z0 T) as (dst & Path & Sent).
   exists dst. split;[exact Path|]. exists Bs,a,m.
   exact (conj X (conj Y (conj Z0 (conj eq_refl Sent)))).
 - destruct (IH u _ _ _ _ H Paid B E T) as (dst & Path & Sent).
   exists dst. split;[exact Path|]. exists Bs,a,m.
   exact (conj X (conj Y (conj Z0 Sent))).
Qed.
Local Transparent leafT.
Lemma leaf_bound q p b I B : scales3 q p -> lin3e233_middle.middle q I -> (2<=exitToken q p I B)%Z ->
 (2<=Z.to_N (exitToken q p I B))%N /\
 exitBoundG (3+z3 q p) b (Z.to_N (exitToken q p I B)) (evenRemainG q p I b).
Proof.
 intros H Mid Two. split;[lia|]. split;[|split].
 - pose proof (paidG_eq p) as PU.
   refine (returned_large q p I (paidG p) (B+olen1 (lastObj p (paidG p))) _ H Mid ltac:(lia) _).
   rewrite Z2N.id by lia. unfold exitToken. lia.
 - exact (spend_any q p I b H Mid).
 - exact (reserve_any q p I b H Mid).
Qed.
Theorem restoreT ds ss r s n l p b v0 dst :
 scales3 (child_size ds) p ->
 fallenT ds ss r s n l p b v0 dst ->
 exists Bs, (2<=Z.to_N (tokT ds ss r p))%N /\
 (8*p4 (3+z3 (child_size ds) p)<=Z.of_nat (gapT ds ss r p b))%Z /\ ge2 Bs /\
 exitBoundG (3+z3 (child_size ds) p) b (Z.to_N (tokT ds ss r p)) (gapT ds ss r p b) /\
 dst=overflow3 l Bs (3+z3 (child_size ds) p) (Z.to_N (tokT ds ss r p)) (gapT ds ss r p b) v0 /\
 forall v R P, gapsR Bs ([S0]^^v *> den R 0inf)=
 [S0]^^(N.to_nat (bigToken s n-2)) *>
 denZ P (zoneT ds (cleared ds ss r (N.of_nat (v+2))) []) R.
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l H T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] z];try contradiction.
 destruct T as (Bs & a & m & X & Y & M & T).
 destruct t as [|f t].
 - destruct T as (-> & Mid & Two & Tail & ->).
   destruct (leaf_bound _ p b _ _ H Mid Two) as (Low & Bd).
   exists Bs. refine (conj Low (conj Tail (conj Y (conj Bd (conj eq_refl _))))).
   intros v R P. unfold denZ. rewrite cleared_runs.
   replace v with (N.to_nat (N.of_nat (v+2)-2)) at 1 by lia.
   exact (restore_row _ _ _ _ _ _ _ _ X).
 - set (row:=(rs,G,Some g,Some gf)) in *.
   set (r':=forecast d r (brief row)).
   destruct (IH z r' a m (ls l (btoks Bs)) H T) as (Us & Low & Price & Ge & Bd & Run & A).
   exists (Us++Bs). split;[exact Low|]. split;[exact Price|].
   split;[apply Forall_app;exact (conj Ge Y)|]. split;[exact Bd|]. split.
   + unfold overflow3 in *. rewrite btoks_app,ls_app3. exact Run.
   + intros v R P. rewrite lin3e9_ret.gapsR_app,(A v R P).
     unfold denZ. rewrite !cleared_runs,(child_coin d r rs G g gf a m M).
     exact (restore_row _ _ _ _ _ _ (coin d r row) (rebuild (f::t) z r' (N.of_nat (v+2)) R) X).
Qed.
Theorem exit_stepT n Fb Q d ds row t c p b r :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let f:=3+z3 (child_size (d::ds)) p in
 let a:=Z.to_N (tokT (d::ds) (row::t) rr p) in let g:=gapT (d::ds) (row::t) rr p b in
 dP d=upperP ka -> scales3 (child_size (d::ds)) p ->
 paidG p<=b -> (16*p4 f<=Z.of_nat b)%Z ->
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 shortPath d ds row t rr ->
 irrFar n Fb true (S (S p)) b r Q (zoneT (d::ds) (row::t) []) c ->
 exists dst, (2<=a)%N /\ (8*p4 f<=Z.of_nat g)%Z /\ exitBoundG f b a g /\
 c -[tm]->+ dst /\
 irrFar n Fb false f g r (S Q) (zoneT (d::ds) (cleared (d::ds) (row::t) rr a) []) dst.
Proof.
 intros ka rr f a g E Size Paid High Young Room H (F & R & Far & Free).
 destruct (path_stopT n Fb R Q d ds row t c E H Free) as (mid & Path & u & x & Carry & Stop).
 destruct (rows_overT _ _ _ _ _ _ R p b r mid Size Paid High Far Stop) as (mid2 & Run & Fall).
 destruct (restoreT _ _ _ _ _ _ _ _ _ _ Size Fall) as (Bs & Low & Price & Ge & Bd & -> & Gap).
 change (2<=a)%N in Low. change (8*p4 f<=Z.of_nat g)%Z in Price. change (exitBoundG f b a g) in Bd.
 change (mid -[tm]->+ overflow3 (freeLeftT n Fb Q) Bs f a g r) in Run.
 assert (Z1:Fin (lin3m2_ahalf.WOv f *> [S0]^^g *> r)).
 { apply Fin_app. apply Fin_pow. exact F. }
 destruct Z1 as (R' & U).
 specialize (Gap (N.to_nat a-2) R' (upperP ka)). rewrite <-U in Gap.
 rewrite <-(lin3e13_turn.rs_tl0_rep (N.to_nat a-2) (lin3m2_ahalf.WOv f *> [S0]^^g *> r)) in Gap.
 replace (N.of_nat (N.to_nat a-2+2)) with a in Gap by (clear - Low;lia).
 destruct (shift_roomO true n Fb Q u x Bs (repeat Tp (S (N.to_nat a-2))) (lin3m2_ahalf.WOv f *> [S0]^^g *> r) R' _
    Young Room Carry Ge eq_refl Gap) as (last & Move & A).
 rewrite over_frozen in Run by exact Low. rewrite left_true,free_true in *.
 exists last. refine (conj Low (conj Price (conj Bd (conj _ (conj F (ex_intro _ R' (conj U A))))))).
 exact (progress_trans _ _ _ _ Path (progress_trans _ _ _ _ Run Move)).
Qed.
