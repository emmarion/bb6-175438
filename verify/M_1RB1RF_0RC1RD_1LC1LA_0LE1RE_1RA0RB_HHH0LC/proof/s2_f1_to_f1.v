(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List PArith NArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_e25_far2 b2_to_r6_sym.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3s2_frame.
Import Individual62 ES_v3 lin3r_rules lin3b2_rle lin3b2_sim lin3d1_sim6 lin3s2_level0 List Arith Lia NArith PArith Bool ListNotations.
Record FEntry := mkF { fq : Q; fL : list run; fs : Sym; fR : list run; fcap : N; fout : rcfg }.
Definition FrameOK (e : FEntry) : Prop :=
  forall r, exists t, denoteF (fq e, fL e, fs e, fR e ++ [(S0, fcap e)]) r -[tm]->> t / denoteF (fout e) r.
Definition Q_eqb (a b : Q) : bool :=
  match a, b with A, A | B, B | C, C | D, D | E, E | F, F => true | _, _ => false end.
Lemma Q_eqb_eq a b : Q_eqb a b = true -> a = b.
Proof. destruct a, b; cbn; congruence. Qed.
Definition frame_one (e : FEntry) (c : rcfg) : option (rcfg * N) :=
  let '(q, LL, s, RR) := c in
  if Q_eqb q (fq e) && sym_eqb s (fs e) && runs_eqb LL (fL e) then
    match strip (fR e) RR with
    | Some ((S0, G) :: Rr) =>
      if (fcap e <=? G)%N then
        let '(q', L', s', R') := fout e in Some ((q', L', s', R' ++ pushm S0 (G - fcap e) Rr), 0%N)
      else None
    | _ => None
    end
  else None.
Lemma ntn_sub' a b : (a <= b)%N -> N.to_nat a + N.to_nat (b - a) = N.to_nat b.
Proof. intro H. lia. Qed.
Lemma frame_apply_gen (q : Q) (L0 Lc : list run) (s : Sym) (cap : N) (q' : Q) (L' : list run) (s' : Sym)
  (R' : list run) G Rr :
  (forall r, exists t, denoteF (q, L0, s, Lc ++ [(S0, cap)]) r -[tm]->> t / denoteF (q', L', s', R') r) ->
  (cap <= G)%N -> LB (denote (q, L0, s, Lc ++ (S0, G) :: Rr)) (denote (q', L', s', R' ++ pushm S0 (G - cap) Rr)) 0.
Proof.
  intros HF HG. destruct (HF ([S0]^^(N.to_nat (G - cap)) *> den Rr 0inf)) as (t & H).
  rewrite !denoteF_eq in H. rewrite !denote_eq. exists t. split; [apply Nat.le_0_l|].
  rewrite !den_app, pushm_den. rewrite den_app in H. cbn [den] in H |- *.
  rewrite app_lpow_add, ntn_sub' in H by exact HG. exact H.
Qed.
Lemma frame_one_sound e c c' k : FrameOK e -> frame_one e c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  intro HF. destruct c as [[[q LL] s] RR]. unfold frame_one.
  destruct (Q_eqb q (fq e) && sym_eqb s (fs e) && runs_eqb LL (fL e)) eqn:E1; [|discriminate].
  apply andb_prop in E1 as [E1 E3]. apply andb_prop in E1 as [E1 E2].
  apply Q_eqb_eq in E1. apply sym_eqb_true in E2. apply runs_eqb_eq in E3. subst q s LL.
  destruct (strip (fR e) RR) as [[|[[] G] Rr]|] eqn:ES; try discriminate.
  destruct (N.leb_spec (fcap e) G) as [HG|]; [|discriminate].
  unfold FrameOK in HF. destruct (fout e) as [[[q' L'] s'] R'] eqn:EO.
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  apply strip_spec in ES. subst RR.
  destruct e as [fq0 fL0 fs0 fR0 cap0 out0]. cbn in *. subst out0.
  exact (frame_apply_gen fq0 fL0 fR0 fs0 cap0 q' L' s' R' G Rr HF HG).
Qed.
Fixpoint try_frame (tbl : list FEntry) (c : rcfg) : option (rcfg * N) :=
  match tbl with
  | [] => None
  | e :: tbl' => match frame_one e c with Some r => Some r | None => try_frame tbl' c end
  end.
Theorem try_frame_sound tbl c c' k : Forall FrameOK tbl -> try_frame tbl c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  induction tbl as [|e tbl IH]; intros HT; [discriminate|]. inversion HT as [|e0 tbl0 He Ht]; subst.
  cbn [try_frame]. destruct (frame_one e c) as [[c1 k1]|] eqn:E.
  - intro H. apply Some_pair_inj in H. destruct H as [<- <-]. exact (frame_one_sound e c c1 k1 He E).
  - exact (IH Ht).
Qed.
Lemma FrameOK_sim6 e K : fst (sim6 K (fq e, fL e, fs e, fR e ++ [(S0, fcap e)])) = fout e -> FrameOK e.
Proof.
  intros H r. destruct (sim6 K (fq e, fL e, fs e, fR e ++ [(S0, fcap e)])) as [c' n] eqn:E.
  cbn [fst] in H. subst c'. destruct (sim6_sound K _ _ n E r) as (t & _ & Ht). exists t. exact Ht.
Qed.
End lin3s2_frame.

Module lin3s2_f1.
Import lin3b2_rle lin3d1_sim6 lin3s2_frame.
Definition fQ0 : Q := C.
Definition fS0 : Sym := S1.
Definition fL0 : list run := [(S0, 2%N); (S1, 1501199865107552480%N); (S0, 1%N); (S1, 2%N); (S0, 1%N); (S1, 580281974%N); (S0, 1%N); (S1, 2%N); (S0, 1%N); (S1, 539584118%N); (S0, 1%N); (S1, 2%N); (S0, 1%N); (S1, 537040502%N); (S0, 1%N); (S1, 2%N); (S0, 1%N); (S1, 536881526%N); (S0, 1%N); (S1, 2%N); (S0, 1%N); (S1, 536871590%N); (S0, 1%N); (S1, 2%N); (S0, 1%N); (S1, 516174180%N)].
Definition fR0 : list run := [(S0, 3%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 15%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 3%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 3%N); (S0, 1%N); (S1, 6%N); (S0, 2%N); (S1, 3%N); (S0, 1%N); (S1, 3%N); (S0, 1%N); (S1, 6%N); (S0, 2%N); (S1, 6%N); (S0, 1%N); (S1, 7%N); (S0, 1267650600227460787160298640812%N); (S0, 1949533126167276326179544955223155272%N); (S1, 6%N); (S0, 2658455991569831745807614120560691028%N); (S1, 6%N); (S0, 2658455991569831745807614120560718244%N); (S1, 6%N); (S0, 2658455991569831745807614120561153700%N); (S1, 6%N); (S0, 2658455991569831745807614120568120996%N); (S1, 6%N); (S0, 2658455991569831745807614120679597732%N); (S1, 6%N); (S0, 2658455991569831745807614122463225508%N); (S1, 6%N); (S0, 2658455991569831745807614151001269924%N); (S1, 6%N); (S0, 2658455991569831745807614607609980580%N); (S1, 6%N); (S0, 2658455991569831745807621913349351076%N); (S1, 6%N); (S0, 2658455991569831745807738805179279012%N); (S1, 6%N); (S0, 2658455991569831745809609074458125988%N); (S1, 6%N); (S0, 2658455991569831745839533382919677604%N); (S1, 6%N); (S0, 2658455991569831746318322318304503460%N); (S1, 6%N); (S0, 2658455991569831753978945284461717156%N); (S1, 6%N); (S0, 2658455991569831876548912742977136292%N); (S1, 6%N); (S0, 2658455991569833837668392079223842468%N); (S1, 6%N); (S0, 2658455991569865215580061459171141284%N); (S1, 6%N); (S0, 2658455991570367262166771538327922340%N); (S1, 6%N); (S0, 2658455991578400007554132804836419236%N); (S1, 6%N); (S0, 2658455991706923933751913068972369572%N); (S1, 6%N); (S0, 2658455993763306752916397295147574948%N); (S1, 6%N); (S0, 2658456026665431859548144913950860964%N); (S1, 6%N); (S0, 2658456553099433565656106814803437220%N); (S1, 6%N); (S0, 2658464976043460863383497228444657316%N); (S1, 6%N); (S0, 2658599743147897627021743846704178852%N); (S1, 6%N); (S0, 2660756016818885845233689738856523428%N); (S1, 6%N); (S0, 2695256395554697336624824013294036644%N); (S1, 6%N)].
Definition fK0 : positive := 74549.
Definition fQ1 : Q := C.
Definition fS1 : Sym := S1.
Definition fL1 : list run := [(S0, 2%N); (S1, 1501199865107552480%N); (S0, 1%N); (S1, 2%N); (S0, 1%N); (S1, 580281974%N); (S0, 1%N); (S1, 2%N); (S0, 1%N); (S1, 539584118%N); (S0, 1%N); (S1, 2%N); (S0, 1%N); (S1, 537040502%N); (S0, 1%N); (S1, 2%N); (S0, 1%N); (S1, 536881526%N); (S0, 1%N); (S1, 2%N); (S0, 1%N); (S1, 536871590%N); (S0, 1%N); (S1, 2%N); (S0, 1%N); (S1, 516174180%N)].
Definition fR1 : list run := [(S0, 3%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 15%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 3%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 3%N); (S0, 1%N); (S1, 6%N); (S0, 2%N); (S1, 3%N); (S0, 1%N); (S1, 3%N); (S0, 1%N); (S1, 6%N); (S0, 2%N); (S1, 6%N); (S0, 1%N); (S1, 7%N); (S0, 1267650600227460787160298640812%N); (S0, 1949533126167276326179544955223155089%N); (S1, 6%N); (S0, 2658455991569831745807614120560688760%N); (S1, 6%N); (S0, 2658455991569831745807614120560681956%N); (S1, 6%N); (S0, 2658455991569831745807614120560573092%N); (S1, 6%N); (S0, 2658455991569831745807614120558831268%N); (S1, 6%N); (S0, 2658455991569831745807614120530962084%N); (S1, 6%N); (S0, 2658455991569831745807614120085055140%N); (S1, 6%N); (S0, 2658455991569831745807614112950544036%N); (S1, 6%N); (S0, 2658455991569831745807613998798366372%N); (S1, 6%N); (S0, 2658455991569831745807612172363523748%N); (S1, 6%N); (S0, 2658455991569831745807582949406041764%N); (S1, 6%N); (S0, 2658455991569831745807115382086330020%N); (S1, 6%N); (S0, 2658455991569831745799634304970942116%N); (S1, 6%N); (S0, 2658455991569831745679937071124735652%N); (S1, 6%N); (S0, 2658455991569831743764781329585432228%N); (S1, 6%N); (S0, 2658455991569831713122289464956577444%N); (S1, 6%N); (S0, 2658455991569831222842419630894900900%N); (S1, 6%N); (S0, 2658455991569823378364502285908076196%N); (S1, 6%N); (S0, 2658455991569697866717824766118880932%N); (S1, 6%N); (S0, 2658455991567689680370984449491756708%N); (S1, 6%N); (S0, 2658455991535558698821539383457769124%N); (S1, 6%N); (S0, 2658455991021462994030418326913967780%N); (S1, 6%N); (S0, 2658455982795931717372481422213146276%N); (S1, 6%N); (S0, 2658455851187431290845490947000002212%N); (S1, 6%N); (S0, 2658453745451424466413643343589697188%N); (S1, 6%N); (S0, 2658420053675315275504081689024816804%N); (S1, 6%N); (S0, 2657880985257568220951095215986730660%N); (S1, 6%N); (S0, 2649255890573615348103311647377352356%N); (S1, 6%N); (S0, 2511254375630369382538774549627299492%N); (S1, 6%N); (S0, 664613997892457936451903530140172286%N); (S1, 6%N); (S0, 166153499473114484112975882535043070%N); (S1, 6%N); (S0, 41538374868278621028243970633760766%N); (S1, 6%N); (S0, 10384593717069655257060992658440190%N); (S1, 6%N); (S0, 2596148429267413814265248164610046%N); (S1, 6%N); (S0, 649037107316853453566312041152510%N); (S1, 6%N); (S0, 162259276829213363391578010288126%N); (S1, 6%N); (S0, 40564819207303340847894502572030%N); (S1, 6%N); (S0, 10141204801825835211973625643006%N); (S1, 6%N); (S0, 2535301200456458802993406410750%N); (S1, 6%N); (S0, 633825300114114700748351602686%N); (S1, 6%N); (S0, 158456325028528675187087900670%N); (S1, 6%N); (S0, 39614081257132168796771975166%N); (S1, 6%N); (S0, 9903520314283042199192993790%N); (S1, 6%N); (S0, 2475880078570760549798248446%N); (S1, 6%N); (S0, 618970019642690137449562110%N); (S1, 6%N); (S0, 154742504910672534362390526%N); (S1, 6%N); (S0, 38685626227668133590597630%N); (S1, 6%N); (S0, 9671406556917033397649406%N); (S1, 6%N); (S0, 2417851639229258349412350%N); (S1, 6%N); (S0, 604462909807314587353086%N); (S1, 6%N); (S0, 151115727451828646838270%N); (S1, 6%N); (S0, 37778931862957161709566%N); (S1, 6%N); (S0, 9444732965739290427390%N); (S1, 6%N); (S0, 2361183241434822606846%N); (S1, 6%N); (S0, 590295810358705651710%N); (S1, 6%N); (S0, 147573952589676412926%N); (S1, 6%N); (S0, 36893488147419103230%N); (S1, 6%N); (S0, 9223372036854775806%N); (S1, 6%N); (S0, 2305843009213693950%N); (S1, 6%N); (S0, 576460752303423486%N); (S1, 6%N); (S0, 144115188075855870%N); (S1, 6%N); (S0, 36028797018963966%N); (S1, 6%N); (S0, 9007199254740990%N); (S1, 6%N); (S0, 2251799813685246%N); (S1, 6%N); (S0, 562949953421310%N); (S1, 6%N); (S0, 140737488355326%N); (S1, 6%N); (S0, 35184372088830%N); (S1, 6%N); (S0, 8796093022206%N); (S1, 6%N); (S0, 2199023255550%N); (S1, 6%N); (S0, 549755813886%N); (S1, 6%N); (S0, 137438953470%N); (S1, 6%N); (S0, 34359738366%N); (S1, 6%N); (S0, 8589934590%N); (S1, 6%N); (S0, 2147483646%N); (S1, 6%N); (S0, 536870910%N); (S1, 6%N); (S0, 134217726%N); (S1, 6%N); (S0, 33554430%N); (S1, 6%N); (S0, 8388606%N); (S1, 6%N); (S0, 2097150%N); (S1, 6%N); (S0, 524286%N); (S1, 6%N); (S0, 131070%N); (S1, 6%N); (S0, 32766%N); (S1, 6%N); (S0, 8190%N); (S1, 6%N); (S0, 2046%N); (S1, 6%N); (S0, 510%N); (S1, 6%N); (S0, 126%N); (S1, 6%N); (S0, 30%N); (S1, 6%N); (S0, 6%N); (S1, 12%N); (S0, 1%N); (S1, 2%N)].
Definition fK1 : positive := 114224.
Definition fQ2 : Q := C.
Definition fS2 : Sym := S1.
Definition fL2 : list run := [(S0, 2%N); (S1, 1501199865107552480%N); (S0, 1%N); (S1, 2%N); (S0, 1%N); (S1, 580281974%N); (S0, 1%N); (S1, 2%N); (S0, 1%N); (S1, 539584118%N); (S0, 1%N); (S1, 2%N); (S0, 1%N); (S1, 537040502%N); (S0, 1%N); (S1, 2%N); (S0, 1%N); (S1, 536881526%N); (S0, 1%N); (S1, 2%N); (S0, 1%N); (S1, 536871590%N); (S0, 1%N); (S1, 2%N); (S0, 1%N); (S1, 516174180%N)].
Definition fR2 : list run := [(S0, 3%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 15%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 3%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 3%N); (S0, 1%N); (S1, 6%N); (S0, 2%N); (S1, 3%N); (S0, 1%N); (S1, 3%N); (S0, 1%N); (S1, 6%N); (S0, 2%N); (S1, 6%N); (S0, 1%N); (S1, 7%N); (S0, 1267650600227460787160298640812%N); (S0, 1949533126167276326179544955223155272%N); (S1, 6%N); (S0, 2658455991569831745807614120560691028%N); (S1, 6%N); (S0, 2658455991569831745807614120560718244%N); (S1, 6%N); (S0, 2658455991569831745807614120561153700%N); (S1, 6%N); (S0, 2658455991569831745807614120568120996%N); (S1, 6%N); (S0, 2658455991569831745807614120679597732%N); (S1, 6%N); (S0, 2658455991569831745807614122463225508%N); (S1, 6%N); (S0, 2658455991569831745807614151001269924%N); (S1, 6%N); (S0, 2658455991569831745807614607609980580%N); (S1, 6%N); (S0, 2658455991569831745807621913349351076%N); (S1, 6%N); (S0, 2658455991569831745807738805179279012%N); (S1, 6%N); (S0, 2658455991569831745809609074458125988%N); (S1, 6%N); (S0, 2658455991569831745839533382919677604%N); (S1, 6%N); (S0, 2658455991569831746318322318304503460%N); (S1, 6%N); (S0, 2658455991569831753978945284461717156%N); (S1, 6%N); (S0, 2658455991569831876548912742977136292%N); (S1, 6%N); (S0, 2658455991569833837668392079223842468%N); (S1, 6%N); (S0, 2658455991569865215580061459171141284%N); (S1, 6%N); (S0, 2658455991570367262166771538327922340%N); (S1, 6%N); (S0, 2658455991578400007554132804836419236%N); (S1, 6%N); (S0, 2658455991706923933751913068972369572%N); (S1, 6%N); (S0, 2658455993763306752916397295147574948%N); (S1, 6%N); (S0, 2658456026665431859548144913950860964%N); (S1, 6%N); (S0, 2658456553099433565656106814803437220%N); (S1, 6%N); (S0, 2658464976043460863383497228444657316%N); (S1, 6%N); (S0, 2658599743147897627021743846704178852%N); (S1, 6%N); (S0, 2660756016818885845233689738856523428%N); (S1, 6%N); (S0, 2695256395554697336624824013294036644%N); (S1, 6%N); (S0, 28067101810281626068901340506593236617879114235878332456560287152740429530%N); (S1, 7%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 6%N); (S0, 1%N); (S1, 3%N); (S0, 1%N); (S1, 3%N); (S0, 1%N); (S1, 3%N); (S0, 1%N); (S1, 12%N); (S0, 1%N); (S1, 6%N)].
Definition fK2 : positive := 74549.
Definition fcap1 : N := 2 ^ 480.
Definition inp0 : rcfg := (fQ0, fL0, fS0, fR0 ++ [(S0, fcap1)]).
Definition inp1 : rcfg := (fQ1, fL1, fS1, fR1 ++ [(S0, fcap1)]).
Definition inp2 : rcfg := (fQ2, fL2, fS2, fR2 ++ [(S0, fcap1)]).
Definition out0 : rcfg := Eval vm_compute in fst (sim6 fK0 inp0).
Definition out1 : rcfg := Eval vm_compute in fst (sim6 fK1 inp1).
Definition out2 : rcfg := Eval vm_compute in fst (sim6 fK2 inp2).
Definition ent0 : FEntry := mkF fQ0 fL0 fS0 fR0 fcap1 out0.
Definition ent1 : FEntry := mkF fQ1 fL1 fS1 fR1 fcap1 out1.
Definition ent2 : FEntry := mkF fQ2 fL2 fS2 fR2 fcap1 out2.
Lemma ent0_ok : FrameOK ent0.
Proof. apply (FrameOK_sim6 ent0 fK0). (lazymatch goal with |- @eq ?A _ ?b => vm_cast_no_check (@eq_refl A b) end). Qed.
Lemma ent1_ok : FrameOK ent1.
Proof. apply (FrameOK_sim6 ent1 fK1). (lazymatch goal with |- @eq ?A _ ?b => vm_cast_no_check (@eq_refl A b) end). Qed.
Lemma ent2_ok : FrameOK ent2.
Proof. apply (FrameOK_sim6 ent2 fK2). (lazymatch goal with |- @eq ?A _ ?b => vm_cast_no_check (@eq_refl A b) end). Qed.
Definition tbl1 : list FEntry := [ent0; ent1; ent2].
Lemma tbl1_ok : Forall FrameOK tbl1.
Proof. repeat constructor; [exact ent0_ok | exact ent1_ok | exact ent2_ok]. Qed.
End lin3s2_f1.
