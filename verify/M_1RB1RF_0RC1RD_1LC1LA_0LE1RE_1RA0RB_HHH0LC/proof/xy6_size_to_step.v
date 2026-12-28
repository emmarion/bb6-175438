(* 2 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import b2_to_s3_walk c5_to_f84_kind d0_to_e18_cycle e112_to_e216_room e131_to_f79_base e209_to_zq_tail e221_to_e308_gate
 e242_to_f44_endv e270_to_e615_leaf e318_to_i23_rows e39_to_w48_pow e450_to_xw2_fold e478_to_e478_gen e556_to_i44_tape e623_to_w03_size
 e724_to_xv5_poly e74_to_e96_ind e764_to_ya6_gone e768_to_ya5_kstop ex1_to_ya1_cond f01_to_xw2_walk f80_to_zh8_top.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xy6_size.
(* The child crosses into the line between the entry and exit heights
   of its top row. Its old register price is already paid at entry. *)
Import lin3e41_tow lin3e20_zone lin3e221_loop lin3e35_kap lin3e584_row lin3e699_guard lin3v19_hbot.
Theorem child_bounds n z hh N y :
 let k:=level n in let T:=dP (profile k (S z)) in
 k=z+7 -> 2*hh<=8*lastTurn k+42 -> lin3f49_tail.tailRange k (S z) N ->
 baseH n hh+(3*T+9)+Pnx T+N+6<=y ->
 y<=13*T+(6+3*T+Pnx T+12)+N+8 ->
 3*lin3e112_cls.qE (S n)+24<=y /\ lin3v19_floor.resOf n+21<=y /\ PEof (Pnx T)<=y /\
 exists v,y=S v /\ lin3v17_lsize.handWin (S n) (S z) v.
Proof.
 intros k T K Hhi [NL NU] Lo Hi. fold T in NL,NU.
 destruct (lin3v05_band.top_facts k z K) as (HF & HT & _ & _ & Hz & _ & P1 & _ & _ & Next).
 cbv zeta in HF,HT,Next. fold T in HT,Next.
 pose proof (lin3v05_band.alt_closed k z) as A. fold T in A.
 assert (Cap:y<=29*T) by (unfold Pnx in Hi,NU;clear -Hi NU HT A Hz;lia).
 pose proof (lin3v19_floor.base_floor n z hh K Hhi) as BF. cbv zeta in BF. fold k T in BF.
 assert (Floor:16*T+32*4^(5+z)+2*z+62<=y+2*P0K k).
 { unfold Pnx in NL,Lo. clear -NL Lo BF A. lia. }
 assert (LS:level (S n)=S k) by reflexivity.
 pose proof (lin3v17_lsize.top_heights (S n) (S z) ltac:(rewrite LS;lia)) as Heights.
 cbv zeta in Heights. rewrite LS in Heights.
 pose proof (lin3e742_level.next_qE n) as Q. fold k in Q.
 unfold lin3v19_floor.resOf,lin3v17_lsize.handWin. cbv zeta. rewrite LS.
 replace (S z+3) with (S k-4) by lia.
 clear -Heights Next P1 Q HT HF Hz Cap Floor.
 destruct y as [|v];[lia|]. split;[lia|]. split;[lia|]. split;[unfold PEof,Pnx;lia|].
 exists v. split;[reflexivity|lia].
Qed.
End lin3xy6_size.

Module lin3xy6_step.
(* The child reads every row after the root in one walk. If the root
   visits the first row once more, that row restores the missing height. *)
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e93_sweep lin3e221_loop lin3e223_place lin3e584_row lin3e699_guard lin3e714_train
 lin3f02_site lin3f27_link lin3f31_ten lin3f44_endv lin3f49_tail lin3v19_hbot.
Local Opaque lastTurn.
Definition RowsB n z hh (carry:bool) fr (B:list run->list run) : Prop :=
 let k:=level n in let P:=Pnx (upperP k) in let D:=dP (profile k (S z)) in
 forall q s,baseH n hh<=q+(if carry then P+2 else 0) -> q<=4*D -> frontAt 21 P fr q s ->
 exists o l e y mg fo,lin3f79_base.StepOKL s o l e /\
   frontAt mg D fo y e /\ baseH n hh<=y<=13*D /\
   (forall X,den (B X) 0inf=o (den X 0inf)) /\
   forall w,tenFull k z w -> tenGuard1 mg D w (baseH n hh) (13*D) (21*D) fo.

Definition CrossB n (TD:lin3x48_gstop.tdT) (B0 B:list run->list run) : Prop :=
 forall X c,lin3e729_inner.beforeTwo n (B0 X) c ->
 exists dst,c -[tm]->+ dst /\ lin3w37_stop.childSiteX n TD (B X) dst.

Lemma tail_room k z N : k=z+7 -> tailRange k (S z) N ->
 let D:=dP (profile k (S z)) in
 128<=N /\ N+2<=PEof (Pnx D) /\ 21*D+N+5<=limit N.
Proof.
 intros K Range D. destruct (lin3v05_band.top_facts k z K) as (_ & HT & _ & _ & Hz & _).
 pose proof (lin3v05_band.alt_closed k z) as A.
 unfold tailRange in Range. cbv zeta in Range,HT. fold D in Range,HT,A.
 unfold PEof,Pnx in *. assert (B:128<=N /\ D<=N) by lia.
 split;[lia|]. split;[lia|]. unfold limit. rewrite Nat.pow_2_r. clear -B. nia.
Qed.

Theorem end_B n z (TD:lin3x48_gstop.tdT) hh carry fr B w R (mid:Q*tape) :
 let k:=level n in let D:=dP (profile k (S z)) in
 k=z+7 -> k mod 4=0 -> 2*hh<=8*lastTurn k+42 ->
 lin3w37_chain.childHeadX n z TD hh carry fr -> RowsB n z hh carry fr B ->
 contactTail k (S z) R -> tenFull k z w ->
 lin3w37_stop.childSiteX n TD (B (runsZ D w R)) mid ->
 exists dst,mid -[tm]->+ dst /\ lin3x32_frame.lineEntry n z dst.
Proof.
 intros k D K K4 Hh Head Rows (kind & N & Ns & Sf & Range) Full
   (h & a & t & g & R' & Td & L6 & At).
 destruct (Head _ _ _ _ _ _ (lin3e91_chain.Fb1R (S n)) Td L6)
   as (e1 & y1 & o1 & l1 & Run1 & M1 & Lo & Hi & Eq).
 destruct (Rows y1 e1 Lo Hi M1) as (o2 & l2 & e2 & y2 & mg & fo & Run2 & M2 & Y & Map & Guard).
 pose proof (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2) as Run.
 destruct (tail_room k z N K Range) as (N128 & NP & Lim).
 assert (OK:farOKd kind KE)
   by (destruct kind as [o| | |];cbn [farOKd];[exact (Ns o eq_refl)|discriminate|reflexivity|reflexivity]).
 destruct (lin3f80_f74_low.ten_end mg D w _ _ _ fo y2 e2 kind N R _ _ _
   (Guard w Full) Y M2 Sf OK N128 NP Lim Run)
   as (obj & len & st & r & X & kd & hd & y & b & HS & E0 & Hr & HX & HM & Sz & EK & _ & LB).
 assert (Gain:6<=lin3f80_f74_low.pairGain 0 fo<=9)
   by (destruct fo;cbn [lin3f80_f74_low.pairGain];lia).
 fold k D in Y.
 destruct (lin3xy6_size.child_bounds n z hh N y K Hh Range
   ltac:(fold k D;clear -Y Sz Gain;lia) ltac:(fold k D;clear -Y Sz Gain;lia))
   as (Lo1 & Lo2 & Price & Height).
 pose proof At as At2. destruct At2 as (s' & np & _ & _ & _ & _ & HRp & _).
 refine (lin3f85_top.paid_end (S n) _ _ _ mid obj len st r X kd hd y b _ _
   (proj1 (four_single n K4)) At HS _ Hr HX HM Lo1 Lo2 _ _).
 - rewrite Eq,Map. exact E0.
 - pose proof (LB _ _ HRp) as Len.
   pose proof (lin3f81_top.p4_mono (y+7) (y+9) ltac:(lia)) as M.
   pose proof (lin3f81_top.p4_mono _ (y+9) (Nat.le_trans _ y _ Price (Nat.le_add_r y 9))) as Mp.
   fold k D in Mp. clear -Len M Mp. lia.
 - exact (conj (lin3f83_class.endKind_kinds8 kind kd hd EK) Height).
Qed.

Theorem step_B n0 z (TD:lin3x48_gstop.tdT) hh carry fr B0 B (src:Q*tape) :
 let n:=S n0 in let k:=level n in
 k=z+7 -> k mod 4=0 -> 2*hh<=8*lastTurn k+42 -> CrossB n TD B0 B ->
 lin3w37_chain.childHeadX n z TD hh carry fr -> RowsB n z hh carry fr B ->
 lin3xv4_entry.PassL n0 z B0 -> lin3v05_end.entW n0 z src ->
 exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry n z dst.
Proof.
 intros n k K K4 Hh Site Head Rows Ps Nx.
 destruct (lin3xv4_entry.two_top n0 z K B0 src Ps Nx) as (mid & w & R & R1 & Bt & Full & Stb).
 destruct (Site _ mid Bt) as (dst0 & R2 & End).
 destruct (end_B n z TD hh carry fr B w R dst0 K K4 Hh Head Rows Stb Full End) as (dst & R3 & Fin).
 exists dst. exact (conj (progress_trans _ _ _ _ R1 (progress_trans _ _ _ _ R2 R3)) Fin).
Qed.
End lin3xy6_step.
