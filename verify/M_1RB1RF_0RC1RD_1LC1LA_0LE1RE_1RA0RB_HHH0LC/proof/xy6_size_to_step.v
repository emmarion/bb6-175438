(* 2 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import b2_to_s3_walk c5_to_f84_kind d0_to_e18_cycle e112_to_e216_room e122_to_i44_rear e131_to_f79_base e209_to_zq_tail e221_to_e308_gate
 e242_to_f44_endv e270_to_e615_leaf e318_to_i23_rows e39_to_w48_pow e415_to_e415_join e450_to_xw2_fold e478_to_e478_gen e556_to_i44_tape e623_to_w03_size
 e724_to_xv5_poly e74_to_e96_ind e764_to_ya6_gone e768_to_ya5_kstop e84_to_e734_frozen ex1_to_ya1_cond f01_to_xw2_walk f80_to_zh8_top.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xy6_size.
(* The child crosses into the line between the entry and exit heights
   of its top row. Its old register price is already paid at entry. *)
Import lin3e41_tow lin3e20_zone lin3e221_loop lin3e35_kap lin3e584_row lin3e699_guard lin3v19_hbot.
Theorem child_bounds n z N y :
 let k:=level n in let T:=dP (profile k (S z)) in
 k=z+7 -> lin3f49_tail.tailRange k (S z) N ->
 baseH k T+(3*T+9)+Pnx T+N+6<=y ->
 y<=13*T+(6+3*T+Pnx T+12)+N+8 ->
 3*lin3e112_cls.qE (S n)+24<=y /\ lin3v19_floor.resOf n+21<=y /\ PEof (Pnx T)<=y /\
 exists v,y=S v /\ lin3v17_lsize.handWin (S n) (S z) v.
Proof.
 intros k T K [NL NU] Lo Hi. change (lin3zh0_arrive.parentP k (S (S z))) with T in NL,NU.
 destruct (lin3v05_band.top_facts k (S z) ltac:(lia)) as (HF & HT & Hz & _ & _ & _ & P1 & Next).
 fold T in HT,Next.
 unfold baseH,lin3e223_place.upperP,PK in Lo. unfold Pnx in Lo,Hi.
 assert (LS:level (S n)=S k) by reflexivity.
 pose proof (lin3v17_lsize.top_heights (S n) (S z) ltac:(rewrite LS;lia)) as Heights.
 cbv zeta in Heights. rewrite LS in Heights.
 pose proof (lin3e742_level.next_qE n) as Q. fold k in Q.
 unfold lin3v19_floor.resOf,lin3v17_lsize.handWin. cbv zeta. rewrite LS.
 clear -Heights Next P1 Q HT HF Hz NL NU Lo Hi.
 destruct y as [|v];[lia|]. split;[lia|]. split;[lia|]. split;[unfold PEof,Pnx;lia|].
 exists v. split;[reflexivity|lia].
Qed.
End lin3xy6_size.

Module lin3xy6_step.
(* The child reads every row after the root in one walk. If the root
   visits the first row once more, that row restores the missing height. *)
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e93_sweep lin3e221_loop lin3e223_place lin3e584_row lin3e626_kind lin3e699_guard lin3e714_train
 lin3f02_site lin3f27_link lin3f31_ten lin3f44_endv lin3f49_tail lin3v19_hbot.
Local Opaque lastTurn.
Definition RowsB n z (carry:bool) fr (B:list run->list run) : Prop :=
 let k:=level n in let P:=Pnx (upperP k) in let D:=dP (profile k (S z)) in
 forall q s,baseH k D<=q+(if carry then P+2 else 0) -> q<=4*D -> frontAt 21 P fr q s ->
 exists o l e y mg fo,lin3f79_base.StepOKL s o l e /\
   frontAt mg D fo y e /\ baseH k D<=y<=13*D /\
   (forall X,den (B X) 0inf=o (den X 0inf)) /\
   forall w,tenFull k z w -> tenGuard1 mg D w (baseH k D) (13*D) (21*D) fo.

Theorem close_A n a D w mg lo hi yhi fr q s kind N R o1 l1 c t g Rc res (Pr:kd->nat->nat->Prop) :
 let C:=Pnx D in let h:=q+5+3*D+lin3f80_f74_low.pairGain 0 fr+C+4 in
 D=lin3i25_sizes.rowP (Pnx (upperP (level n))) a -> tenGuard1 mg D w lo hi yhi fr -> lo<=q<=hi -> frontAt mg D fr q s ->
 suffix kind N=den R 0inf -> farOKd kind KE ->
 128<=N -> N+2<=PEof C -> yhi+N+5<=limit N ->
 lin3f79_base.StepOKL (lin3e112_join.scE (S n)) o1 l1 s ->
 lin3f02_child.atChild (S n) t g Rc c ->
 lin3e706_join.incoming (S n) t g Rc 0inf=o1 (den (runsZ D w R) 0inf) ->
 Nat.even (S n)=false ->
 (forall kd hd y,lin3f83_kind.endKind kind 0 kd hd -> h+N+2<=y<=h+N+8 ->
  (kind=lin3e626_kind.DeathTrain -> y=h+N+5) ->
  3*lin3e112_cls.qE (S n)+24<=y /\ res+21<=y /\ PEof C<=y+9 /\ Pr kd hd y) ->
 exists dst,c -[tm]->+ dst /\ lin3f85_top.endStateM (S n) Pr res dst.
Proof.
 intros C h HD TG Q M Tail OK N128 NP Lim Run At Eq Odd Done. subst D.
 destruct (lin3f80_f74_low.ten_end mg _ w lo hi yhi fr q s kind N R _ o1 l1
   TG Q M Tail OK N128 NP Lim Run)
   as (obj & len & st & r & X & kd & hd & y & b & HS & E0 & Hr & HX & HM & Sz & EK & Exact & LB).
 destruct (Done kd hd y EK Sz Exact) as (Lo1 & Lo2 & Price & Hy).
 pose proof At as At2. destruct At2 as (s' & np & _ & _ & _ & _ & HRp & _).
 refine (lin3f85_top.paid_end (S n) _ _ _ c obj len st r X kd hd y b res Pr
   Odd At HS _ Hr HX HM Lo1 Lo2 _ Hy).
 - rewrite Eq. exact E0.
 - pose proof (LB _ _ HRp) as Len. fold C in Len.
   pose proof (lin3f81_top.p4_mono (y+7) (y+9) ltac:(lia)) as M1.
   pose proof (lin3f81_top.p4_mono (PEof C) (y+9) Price) as M2.
   clear -Len M1 M2. lia.
Qed.

Theorem end_B n z carry fr B w R (mid:Q*tape) :
 let k:=level n in let D:=dP (profile k (S z)) in
 k=z+7 -> k mod 4=0 ->
 RowsB n z carry fr B ->
 contactTail k (S z) R -> tenFull k z w ->
 lin3w37_chain.childHeadX n z carry fr (B (runsZ D w R)) mid ->
 exists dst,mid -[tm]->+ dst /\ lin3x32_frame.lineEntry n z dst.
Proof.
 intros k D K K4 Rows (kind & N & Ns & Sf & Range) Full
   (g & R' & At & e1 & y1 & o1 & l1 & Run1 & M1 & Lo & Hi & Eq).
 destruct (Rows y1 e1 Lo Hi M1) as (o2 & l2 & e2 & y2 & mg & fo & Run2 & M2 & Y & Map & Guard).
 pose proof (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2) as Run.
 destruct (proj1 (lin3v05_end.end_facts n (S (S z)) N ltac:(fold k;lia) Range)) as (N128 & NP & Lim).
 assert (OK:farOKd kind KE)
   by (destruct kind as [o| | |];cbn [farOKd];[exact (Ns o eq_refl)|discriminate|reflexivity|reflexivity]).
 pose proof (lin3v17_lsize.top_is_row k z K) as Top. replace (k-4) with (z+3) in Top by lia. fold D in Top.
 refine (close_A n (z+3) D w mg (baseH k D) (13*D) (21*D) fo y2 e2 kind N R (fun zz:side=>o1 (o2 zz)) (l1+l2)
   mid _ _ _ (lin3v19_floor.resOf n) _ Top (Guard w Full) Y M2 Sf OK N128 NP Lim Run At _ (proj1 (four_single n K4)) _).
 - rewrite Eq,Map. reflexivity.
 - intros kd hd y EK Sz Exact.
   assert (Gain:6<=lin3f80_f74_low.pairGain 0 fo<=9)
     by (destruct fo;cbn [lin3f80_f74_low.pairGain];lia).
   fold k D in Y.
   destruct (lin3xy6_size.child_bounds n z N y K Range
     ltac:(fold k D;clear -Y Sz Gain;lia) ltac:(fold k D;clear -Y Sz Gain;lia))
     as (Lo1 & Lo2 & Price & Height).
   exact (conj Lo1 (conj Lo2 (conj (Nat.le_trans _ y _ Price (Nat.le_add_r y 9))
     (conj (lin3f83_class.endKind_kinds8 kind kd hd EK) Height)))).
Qed.
End lin3xy6_step.
